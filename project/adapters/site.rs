use std::{env, fs, io, path::Path};

// Install the immutable static-site resource into the provider's private staging directory.
fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() != 6 {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected directory, identity and content file"));
    }
    let root = Path::new(&args[0]);
    fs::create_dir(root)?;
    for (name, value) in ["tenant","subject","attempt","artifact"].iter().zip(&args[1..5]) {
        fs::write(root.join(name), value.as_bytes())?;
    }
    let body = fs::read_to_string(&args[5])?;
    fs::write(root.join("index.html"), body.as_bytes())?;
    Ok(())
}
