# Third-party sources

Libraries compiled into the core. Only source files under `cpp/core` include them, so the public headers in `cpp/include` and programs that link the core need neither these files nor any extra library.

| Library | Version | File | SHA-256 | License |
|---|---|---|---|---|
| [JSON for Modern C++](https://github.com/nlohmann/json) | 3.12.0 | `nlohmann/json.hpp` | `aaf127c04cb31c406e5b04a63f1ae89369fccde6d8fa7cdda1ed4f32dfc5de63` | MIT, `nlohmann/LICENSE.MIT` |
| [PicoSHA2](https://github.com/okdshin/PicoSHA2) | 1.0.1 | `picosha2/picosha2.h` | `b13c180161ffac8d0adc81e033e493c409457c4d1258ab9781ac80579ba3bdd8` | MIT, `picosha2/LICENSE` |
| [RapidXML](https://rapidxml.sourceforge.net) | 1.13 | `rapidxml/rapidxml.hpp` | `d61c53fd63f11aef0e18d253746ee800903dc82e4ad3cc533d0fdca69f07c4f9` | Boost or MIT, `rapidxml/license.txt` |
| [Zstandard](https://github.com/facebook/zstd) | 1.5.7 | `zstd/zstd.c` | `208e110a1f052d007242d4eef6ed20a03ab1dc6e13eb2c4ff8d158112120ba8e` | BSD, `zstd/LICENSE` |
| | | `zstd/zstd.h` | `9b4bc8245565c98ccfc61c07749928b57e7c0f6fddb0530c4f6aa1971893d88b` | |
| | | `zstd/zstd_errors.h` | `66a8c3f71d12ea6e797e4f622f31f3f8f81c41b36f48cad4f5de7d8bfb6aac0a` | |

The JSON, SHA-256, and XML libraries are single headers, byte-identical to the upstream releases. To update one, replace the file with the new release and record its version and checksum here.

Zstandard is the one library with a source file of its own, `zstd/zstd.c`, which the core compiles as C. It is upstream's single-file library: the release's sources joined into one file by the release's own script, and so byte-identical to what that script writes. The two headers are the release's `lib/zstd.h` and `lib/zstd_errors.h`, unchanged. To update it, unpack the new release, run `build/single_file_libs/create_single_file_library.sh` there, copy `zstd.c` from that folder and the two headers and `LICENSE` from the release, and record the version and checksums here. Zstandard is offered under the BSD license or the GPLv2; the core takes it under the BSD license.
