#include "zstd_frame.hpp"

#include <zstd/zstd.h>

#include <memory>
#include <stdexcept>

namespace microsimulator::detail {

std::string zstd_frame(std::string_view bytes, int level, bool checksum) {
  const std::unique_ptr<ZSTD_CCtx, decltype(&ZSTD_freeCCtx)> context(ZSTD_createCCtx(),
                                                                     &ZSTD_freeCCtx);
  if (context == nullptr) {
    throw std::runtime_error("could not create a Zstandard compressor");
  }
  const auto set = [&context](ZSTD_cParameter parameter, int value) {
    if (ZSTD_isError(ZSTD_CCtx_setParameter(context.get(), parameter, value)) != 0U) {
      throw std::runtime_error("could not configure the Zstandard compressor");
    }
  };
  set(ZSTD_c_compressionLevel, level);
  set(ZSTD_c_checksumFlag, checksum ? 1 : 0);
  set(ZSTD_c_contentSizeFlag, 1);
  set(ZSTD_c_nbWorkers, 0);
  std::string frame(ZSTD_compressBound(bytes.size()), '\0');
  const auto written =
      ZSTD_compress2(context.get(), frame.data(), frame.size(), bytes.data(), bytes.size());
  if (ZSTD_isError(written) != 0U) {
    throw std::runtime_error(std::string("Zstandard compression failed: ") +
                             ZSTD_getErrorName(written));
  }
  frame.resize(written);
  return frame;
}

}  // namespace microsimulator::detail
