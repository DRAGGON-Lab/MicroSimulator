//! States a cell trap fed by a flowing channel and runs it.
//!
//! ```console
//! cargo run --release --example trap
//! ```

use microsimulator::model::*;

fn main() -> Result<(), microsimulator::Error> {
    let nutrient = signal("nutrient");

    let ecoli = strain("E. coli")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy);

    let device = TrapChannelDevice::default()
        .trap([40.0, 20.0, 1.5])
        .channel_width(20.0);
    let medium = Medium::default().diffusion(40.0).inlet(10.0).initial(10.0);
    let chip = trap_channel(device)
        .flowing(20.0)
        .carrying(&nutrient, medium)
        .washing_out_beyond(50.0);

    let founder = Founder::default().position([35.0, 0.0, 0.0]).length(3.5);
    let mechanics = Mechanics::default()
        .flow_drift(true)
        .load(linear_load(200.0));
    let run = RunOptions::default()
        .seed(42)
        .time_step(0.02)
        .steps(1000)
        .output("trap.json");

    let report = model("trap")
        .inside(chip)
        .inoculate(&ecoli, [founder])
        .mechanics(mechanics)
        .run(&run)?;
    println!(
        "wrote trap.json steps={} time={} cells={}",
        report.completed_steps, report.time, report.cell_count
    );
    Ok(())
}
