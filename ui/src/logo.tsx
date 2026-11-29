// The brand: the μ of the logo, the wordmark it begins, and the name written
// out.

import { useId } from "react";

import { cx } from "./cx.ts";

/**
 * The mark: a slanted μ in the brand's gradient, electric blue at its foot
 * and cyan at its head.
 */
export function LogoMark({
  size = 20,
  className,
}: {
  size?: number;
  className?: string;
}) {
  const gradient = useId();
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 64 64"
      fill="none"
      aria-hidden
      className={className}
    >
      <defs>
        <linearGradient
          id={gradient}
          x1="10"
          y1="60"
          x2="54"
          y2="10"
          gradientUnits="userSpaceOnUse"
        >
          <stop offset="0" stopColor="#0a2bff" />
          <stop offset="0.55" stopColor="#00a8ff" />
          <stop offset="1" stopColor="#00f0e0" />
        </linearGradient>
      </defs>
      <g
        transform="skewX(-13) translate(9 0)"
        stroke={`url(#${gradient})`}
        strokeWidth="13"
        strokeLinejoin="round"
      >
        {/* The stem, which runs below the line and ends in a round foot,
            and the bowl that hangs from it. The strokes are cut flat at
            the top, as the logo's are. */}
        <path d="M17.5 8V52" />
        <circle
          cx="17.5"
          cy="52"
          r="6.5"
          stroke="none"
          fill={`url(#${gradient})`}
        />
        <path d="M17.5 8V29C17.5 37.5 22.5 42 30 42C37.5 42 42.5 37.5 42.5 29V8" />
        {/* The tail that the right stroke ends in. */}
        <path d="M42.5 8V33C42.5 38.5 45.5 42 50 42" />
        <circle
          cx="50"
          cy="42"
          r="6.5"
          stroke="none"
          fill={`url(#${gradient})`}
        />
      </g>
    </svg>
  );
}

// The wordmark: the mark and "Simulator", read together as μSimulator.
export function Logo({
  size = 20,
  className,
}: {
  size?: number;
  className?: string;
}) {
  return (
    <span
      role="img"
      aria-label="MicroSimulator"
      className={cx("inline-flex items-center", className)}
    >
      <LogoMark size={size * 1.15} />
      <span
        aria-hidden
        className="font-display font-bold tracking-[-0.02em] text-ink"
        style={{ fontSize: size, lineHeight: 1, marginLeft: -size * 0.06 }}
      >
        Simulator
      </span>
    </span>
  );
}

/**
 * The name written out, for where it is meant to be read: "Micro" in the
 * brand's gradient, as the μ it stands for is drawn, and "Simulator" in ink.
 */
export function Wordmark({
  size = 20,
  className,
}: {
  size?: number;
  className?: string;
}) {
  return (
    <span
      role="img"
      aria-label="MicroSimulator"
      className={cx(
        "inline-block font-display font-bold tracking-[-0.02em] whitespace-nowrap text-ink",
        className,
      )}
      style={{ fontSize: size, lineHeight: 1.15 }}
    >
      <span
        aria-hidden
        className="bg-[image:var(--ms-gradient)] bg-clip-text text-transparent"
      >
        Micro
      </span>
      <span aria-hidden>Simulator</span>
    </span>
  );
}
