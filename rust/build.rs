//! Builds the engine in `cpp/` with CMake and links it, and writes the
//! document types from the schemas of the specification.

#[path = "codegen/documents.rs"]
mod documents;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

/// Writes the types of the `Model` and `Run` documents to the output folder.
fn write_documents(root: &Path) {
    let specification = root.join("spec/v1alpha1");
    println!("cargo:rerun-if-changed={}", specification.display());
    println!("cargo:rerun-if-changed=codegen");
    let read = |name: &str| -> Value {
        let path = specification.join(name);
        let text =
            fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        serde_json::from_str(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    };
    let model = read("model.schema.json");
    let run = read("run.schema.json");
    let mut generator = documents::Generator::new(&model["$defs"]);
    generator.document(&model);
    generator.document(&run);
    let output = PathBuf::from(env::var("OUT_DIR").expect("cargo sets the output folder"));
    fs::write(output.join("documents.rs"), generator.finish()).expect("the document types");
}

fn main() {
    let manifest =
        PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("cargo sets the manifest directory"));
    let root = manifest
        .parent()
        .expect("the crate sits in the repository")
        .to_path_buf();
    write_documents(&root);
    for watched in ["CMakeLists.txt", "cmake", "cpp"] {
        println!("cargo:rerun-if-changed={}", root.join(watched).display());
    }
    println!("cargo:rerun-if-env-changed=MICROSIMULATOR_CMAKE_BUILD_TYPE");

    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let target_env = env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default();
    let apple = matches!(target_os.as_str(), "macos" | "ios");
    let cuda = env::var_os("CARGO_FEATURE_CUDA").is_some();
    let on = |enabled: bool| if enabled { "ON" } else { "OFF" };

    // The engine is built optimized whatever the profile of the crate: a
    // model steps many times slower without optimization.
    let profile = env::var("MICROSIMULATOR_CMAKE_BUILD_TYPE").unwrap_or_else(|_| "Release".into());
    let built = cmake::Config::new(&root)
        .profile(&profile)
        .define("MICROSIMULATOR_BUILD_PYTHON", "OFF")
        .define("MICROSIMULATOR_BUILD_TESTS", "OFF")
        .define("MICROSIMULATOR_BUILD_EXAMPLES", "OFF")
        .define("MICROSIMULATOR_ENABLE_METAL", on(apple))
        .define("MICROSIMULATOR_ENABLE_CUDA", on(cuda))
        .build_target("microsimulator_core")
        .build();

    // A generator with one configuration writes the library to the build
    // directory, and one with several writes it under the configuration.
    let build = built.join("build");
    println!("cargo:rustc-link-search=native={}", build.display());
    println!(
        "cargo:rustc-link-search=native={}",
        build.join(&profile).display()
    );
    println!("cargo:rustc-link-lib=static=microsimulator_core");

    if apple {
        println!("cargo:rustc-link-lib=c++");
        println!("cargo:rustc-link-lib=framework=Foundation");
        println!("cargo:rustc-link-lib=framework=Metal");
    } else if target_env != "msvc" {
        println!("cargo:rustc-link-lib=stdc++");
    }
    if cuda {
        println!("cargo:rustc-link-lib=cudart");
    }
}
