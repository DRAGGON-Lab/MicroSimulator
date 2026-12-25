#pragma once

#include <compare>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <vector>

// Exact arithmetic on fractions, for decisions that rounding must not make.
namespace microsimulator::detail {

// Raised by a check whose numbers or lists grow beyond what it can hold.
class CheckLimitError : public std::runtime_error {
 public:
  using std::runtime_error::runtime_error;
};

// A whole number that is not negative, of any size up to `max_bits`.
class Natural {
 public:
  static constexpr std::size_t max_bits = 1U << 14U;

  Natural() = default;
  Natural(std::uint64_t value);  // NOLINT(google-explicit-constructor)

  [[nodiscard]] bool is_zero() const noexcept {
    return limbs_.empty();
  }
  [[nodiscard]] bool is_odd() const noexcept {
    return !limbs_.empty() && (limbs_.front() & 1U) != 0;
  }
  [[nodiscard]] std::size_t bits() const noexcept;
  // The value, where it fits.
  [[nodiscard]] std::optional<std::uint64_t> small() const noexcept;

  [[nodiscard]] bool operator==(const Natural&) const = default;
  [[nodiscard]] std::strong_ordering operator<=>(const Natural& other) const noexcept;

  [[nodiscard]] Natural operator+(const Natural& other) const;
  // Needs `other` to be at most this number.
  [[nodiscard]] Natural operator-(const Natural& other) const;
  // Throws CheckLimitError for a product of more than `max_bits`.
  [[nodiscard]] Natural operator*(const Natural& other) const;

  struct Division;
  // Needs a divisor that is not zero.
  [[nodiscard]] Division divided_by(const Natural& divisor) const;
  [[nodiscard]] static Natural gcd(Natural first, Natural second);

 private:
  void double_and_add(bool bit);

  // The least significant first, with no zeros at the end.
  std::vector<std::uint32_t> limbs_;
};

struct Natural::Division {
  Natural quotient;
  Natural remainder;
};

// A fraction in lowest terms.
class Rational {
 public:
  Rational() = default;
  Rational(int value);  // NOLINT(google-explicit-constructor)
  Rational(Natural numerator, Natural denominator, bool negative = false);

  // The shortest decimal that rounds to a finite `value`, which is how a
  // document writes it: a tenth for 0.1F.
  [[nodiscard]] static Rational decimal(float value);

  [[nodiscard]] int sign() const noexcept;
  [[nodiscard]] bool is_whole() const noexcept {
    return denominator_ == Natural(1);
  }
  // The size of the numerator, and the denominator.
  [[nodiscard]] const Natural& numerator() const noexcept {
    return numerator_;
  }
  [[nodiscard]] const Natural& denominator() const noexcept {
    return denominator_;
  }

  [[nodiscard]] bool operator==(const Rational&) const = default;
  [[nodiscard]] std::strong_ordering operator<=>(const Rational& other) const;

  [[nodiscard]] Rational operator-() const;
  [[nodiscard]] Rational operator+(const Rational& other) const;
  [[nodiscard]] Rational operator-(const Rational& other) const;
  [[nodiscard]] Rational operator*(const Rational& other) const;
  // One over zero is zero.
  [[nodiscard]] Rational inverse() const;
  [[nodiscard]] Rational operator/(const Rational& other) const {
    return *this * other.inverse();
  }

  [[nodiscard]] Rational floor() const;
  [[nodiscard]] Rational ceil() const {
    return -(-*this).floor();
  }

 private:
  Natural numerator_;
  Natural denominator_{1};
  bool negative_{false};
};

// `base` to a whole power that is not negative, or nothing where that has more
// than a few thousand bits.
[[nodiscard]] std::optional<Rational> power(const Rational& base, const Rational& exponent);

// The greatest number of which both are whole multiples.
[[nodiscard]] Rational common_step(const Rational& first, const Rational& second);

}  // namespace microsimulator::detail
