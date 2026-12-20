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
        .divides_at(uniform(3.2, 3.8));

    // A channel along y, and a trap off its side halfway along.
    let device = LayoutDevice::default()
        .boxes([
            LayoutDeviceBox::default()
                .low([0.0, 0.0, 0.0])
                .high([20.0, 120.0, 1.5]),
            LayoutDeviceBox::default()
                .low([20.0, 50.0, 0.0])
                .high([60.0, 70.0, 1.5]),
        ])
        .size([60.0, 120.0])
        .ports([
            Port::default().side(Face::YLower).speed(20.0),
            Port::default().side(Face::YUpper),
        ]);
    let medium = Medium::default().diffusion(40.0).inlet(10.0).initial(10.0);
    let chip = layout(device)
        .carrying(&nutrient, medium)
        .removing_cells_where(abs(cell::y() - 60.0).greater_than(50.0));

    let founder = Founder::default().position([55.0, 60.0, 0.75]).length(3.5);
    let mechanics = Mechanics::default().load(linear_load(200.0));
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
