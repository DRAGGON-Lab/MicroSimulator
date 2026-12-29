"""Print the CPU reference example's polymer amounts and mechanical links."""

from pathlib import Path

import microsimulator as ms


def main() -> None:
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    path = Path(__file__).resolve().parents[3] / "examples" / "eps_same_coating.py"
    model, _ = ms.build_model(path, context)
    eps = ms.Signal("EPS")
    print("min     bound    mobile      wall   pair links   wall links")
    for minute in range(5):
        if minute:
            model.run(steps=50, dt=0.02)
        state = model.matrix_state(eps)
        print(
            f"{minute:3} {sum(state['bound_amount']):9.5f} {state['mobile_amount']:9.5f} "
            f"{sum(state['wall_amount']):9.5f} {sum(b.count for b in model.cell_bonds()):12} "
            f"{sum(link.count for link in model.links()):12}"
        )


if __name__ == "__main__":
    main()
