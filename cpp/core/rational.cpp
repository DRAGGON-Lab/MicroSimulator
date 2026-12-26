#include "core/rational.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <numeric>
#include <string_view>
#include <utility>

namespace microsimulator::detail {

namespace {

constexpr unsigned limb_bits = 32;

[[nodiscard]] Natural ten_to(int exponent) {
  Natural result(1);
  for (int count = 0; count < exponent; ++count) {
    result = result * Natural(10);
  }
  return result;
}

}  // namespace

Natural::Natural(std::uint64_t value) {
  for (; value != 0; value >>= limb_bits) {
    limbs_.push_back(static_cast<std::uint32_t>(value));
  }
}

std::size_t Natural::bits() const noexcept {
  return limbs_.empty() ? 0
                        : limbs_.size() * limb_bits -
                              static_cast<std::size_t>(std::countl_zero(limbs_.back()));
}

std::optional<std::uint64_t> Natural::small() const noexcept {
  if (limbs_.size() > 2) {
    return std::nullopt;
  }
  std::uint64_t value = 0;
  for (std::size_t index = limbs_.size(); index-- > 0;) {
    value = (value << limb_bits) | limbs_[index];
  }
  return value;
}

std::strong_ordering Natural::operator<=>(const Natural& other) const noexcept {
  if (limbs_.size() != other.limbs_.size()) {
    return limbs_.size() <=> other.limbs_.size();
  }
  return std::lexicographical_compare_three_way(limbs_.rbegin(), limbs_.rend(),
                                                other.limbs_.rbegin(), other.limbs_.rend());
}

Natural Natural::operator+(const Natural& other) const {
  Natural sum;
  std::uint64_t carry = 0;
  for (std::size_t index = 0; index < std::max(limbs_.size(), other.limbs_.size()) || carry != 0;
       ++index) {
    carry += index < limbs_.size() ? limbs_[index] : 0U;
    carry += index < other.limbs_.size() ? other.limbs_[index] : 0U;
    sum.limbs_.push_back(static_cast<std::uint32_t>(carry));
    carry >>= limb_bits;
  }
  return sum;
}

Natural Natural::operator-(const Natural& other) const {
  Natural difference;
  std::uint64_t borrow = 0;
  for (std::size_t index = 0; index < limbs_.size(); ++index) {
    const std::uint64_t taken = borrow + (index < other.limbs_.size() ? other.limbs_[index] : 0U);
    borrow = limbs_[index] < taken ? 1 : 0;
    difference.limbs_.push_back(
        static_cast<std::uint32_t>((borrow << limb_bits) + limbs_[index] - taken));
  }
  while (!difference.limbs_.empty() && difference.limbs_.back() == 0) {
    difference.limbs_.pop_back();
  }
  return difference;
}

Natural Natural::operator*(const Natural& other) const {
  if (is_zero() || other.is_zero()) {
    return {};
  }
  if (bits() + other.bits() > max_bits) {
    throw CheckLimitError("the numbers are too long to check");
  }
  Natural product;
  product.limbs_.assign(limbs_.size() + other.limbs_.size(), 0);
  for (std::size_t first = 0; first < limbs_.size(); ++first) {
    std::uint64_t carry = 0;
    for (std::size_t second = 0; second < other.limbs_.size(); ++second) {
      carry += std::uint64_t{limbs_[first]} * other.limbs_[second] + product.limbs_[first + second];
      product.limbs_[first + second] = static_cast<std::uint32_t>(carry);
      carry >>= limb_bits;
    }
    product.limbs_[first + other.limbs_.size()] = static_cast<std::uint32_t>(carry);
  }
  if (product.limbs_.back() == 0) {
    product.limbs_.pop_back();
  }
  return product;
}

void Natural::double_and_add(bool bit) {
  std::uint32_t carry = bit ? 1 : 0;
  for (auto& limb : limbs_) {
    const auto next = limb >> (limb_bits - 1);
    limb = (limb << 1U) | carry;
    carry = next;
  }
  if (carry != 0) {
    limbs_.push_back(carry);
  }
}

Natural::Division Natural::divided_by(const Natural& divisor) const {
  if (const auto value = small(), by = divisor.small(); value.has_value() && by.has_value()) {
    return {.quotient = *value / *by, .remainder = *value % *by};
  }
  Division result;
  for (std::size_t bit = bits(); bit-- > 0;) {
    result.remainder.double_and_add(((limbs_[bit / limb_bits] >> (bit % limb_bits)) & 1U) != 0);
    const bool fits = divisor <= result.remainder;
    if (fits) {
      result.remainder = result.remainder - divisor;
    }
    result.quotient.double_and_add(fits);
  }
  return result;
}

Natural Natural::gcd(Natural first, Natural second) {
  const Natural one(1);
  if (first == one || second == one) {
    return one;
  }
  while (!second.is_zero()) {
    if (const auto a = first.small(), b = second.small(); a.has_value() && b.has_value()) {
      return std::gcd(*a, *b);
    }
    first = first.divided_by(second).remainder;
    std::swap(first, second);
  }
  return first;
}

Rational::Rational(int value)
    : numerator_(static_cast<std::uint64_t>(value < 0 ? -std::int64_t{value} : value)),
      negative_(value < 0) {
}

Rational::Rational(Natural numerator, Natural denominator, bool negative)
    : numerator_(std::move(numerator)),
      denominator_(std::move(denominator)),
      negative_(negative && !numerator_.is_zero()) {
  const auto common = Natural::gcd(numerator_, denominator_);
  if (common != Natural(1)) {
    numerator_ = numerator_.divided_by(common).quotient;
    denominator_ = denominator_.divided_by(common).quotient;
  }
}

Rational Rational::decimal(float value) {
  std::array<char, 32> buffer{};
  const auto written = std::to_chars(buffer.data(), buffer.data() + buffer.size(), value,
                                     std::chars_format::scientific);
  const std::string_view text(buffer.data(), written.ptr);
  const auto mark = text.find('e');
  std::uint64_t digits = 0;
  int exponent = 0;
  bool fraction = false;
  for (const char character : text.substr(0, mark)) {
    if (character == '.') {
      fraction = true;
    } else if (character != '-') {
      digits = digits * 10 + static_cast<std::uint64_t>(character - '0');
      exponent -= fraction ? 1 : 0;
    }
  }
  const auto power_text = text.substr(mark + (text[mark + 1] == '+' ? 2 : 1));
  int stated = 0;
  std::from_chars(power_text.data(), power_text.data() + power_text.size(), stated);
  exponent += stated;
  const bool negative = text.front() == '-';
  return exponent < 0 ? Rational(digits, ten_to(-exponent), negative)
                      : Rational(Natural(digits) * ten_to(exponent), 1, negative);
}

int Rational::sign() const noexcept {
  return numerator_.is_zero() ? 0 : negative_ ? -1 : 1;
}

std::strong_ordering Rational::operator<=>(const Rational& other) const {
  if (sign() != other.sign()) {
    return sign() <=> other.sign();
  }
  const auto sizes = numerator_ * other.denominator_ <=> other.numerator_ * denominator_;
  return negative_ ? 0 <=> sizes : sizes;
}

Rational Rational::operator-() const {
  auto opposite = *this;
  opposite.negative_ = !negative_ && !numerator_.is_zero();
  return opposite;
}

Rational Rational::operator+(const Rational& other) const {
  const auto first = numerator_ * other.denominator_;
  const auto second = other.numerator_ * denominator_;
  const auto denominator = denominator_ * other.denominator_;
  if (negative_ == other.negative_) {
    return {first + second, denominator, negative_};
  }
  return first >= second ? Rational(first - second, denominator, negative_)
                         : Rational(second - first, denominator, other.negative_);
}

Rational Rational::operator-(const Rational& other) const {
  return *this + -other;
}

Rational Rational::operator*(const Rational& other) const {
  return {numerator_ * other.numerator_, denominator_ * other.denominator_,
          negative_ != other.negative_};
}

Rational Rational::inverse() const {
  return numerator_.is_zero() ? Rational() : Rational(denominator_, numerator_, negative_);
}

Rational Rational::floor() const {
  auto [quotient, remainder] = numerator_.divided_by(denominator_);
  if (negative_ && !remainder.is_zero()) {
    quotient = quotient + Natural(1);
  }
  return {std::move(quotient), 1, negative_};
}

std::optional<Rational> power(const Rational& base, const Rational& exponent) {
  constexpr std::size_t enough_bits = Natural::max_bits / 4;
  if (exponent.sign() == 0) {
    return Rational(1);
  }
  if (base.sign() == 0 || base == Rational(1)) {
    return base;
  }
  const auto count = exponent.numerator().small();
  const auto longest = std::max(base.numerator().bits(), base.denominator().bits());
  if (!count.has_value() || *count > enough_bits || *count * longest > enough_bits) {
    return std::nullopt;
  }
  Rational result(1);
  for (int bit = std::bit_width(*count); bit-- > 0;) {
    result = result * result;
    if (((*count >> static_cast<unsigned>(bit)) & 1U) != 0) {
      result = result * base;
    }
  }
  return result;
}

Rational common_step(const Rational& first, const Rational& second) {
  return {Natural::gcd(first.numerator() * second.denominator(),
                       second.numerator() * first.denominator()),
          first.denominator() * second.denominator()};
}

}  // namespace microsimulator::detail
