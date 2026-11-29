import { buttonClass, LogoMark } from "@microsimulator/ui";
import { Link } from "react-router";

export function NotFound() {
  return (
    <div className="mx-auto flex max-w-[34rem] flex-col items-start px-6 py-28">
      <LogoMark size={40} />
      <h1 className="mt-7 font-display text-[34px] leading-tight font-semibold tracking-[-0.02em]">
        There is no page at this address
      </h1>
      <p className="mt-3 text-muted">
        It may have moved, or the link that led here may be mistyped.
      </p>
      <div className="mt-8 flex gap-3">
        <Link to="/" className={buttonClass({ variant: "solid", size: "lg" })}>
          Go to the home page
        </Link>
        <Link to="/docs" className={buttonClass({ size: "lg" })}>
          Read the docs
        </Link>
      </div>
    </div>
  );
}
