// A small drawing of each kind of device, seen from above, for a list of
// models.

import type { DeviceType } from "./format.ts";

const drawings: Record<DeviceType, React.ReactNode> = {
  Substrate: (
    <>
      <path d="M3 19H25M5 23L9 19M12 23L16 19M19 23L23 19" />
      <rect x="7" y="10" width="14" height="6" rx="3" />
    </>
  ),
  // Open space, bounded by whatever walls a model states.
  Chamber: (
    <rect x="6" y="6" width="16" height="16" rx="2" strokeDasharray="3 2.5" />
  ),
  // A channel along one side, and a trap that opens onto it.
  TrapChannel: (
    <>
      <path d="M8 4V24" />
      <path d="M4 4V24" />
      <path d="M8 9H22V19H8" />
    </>
  ),
  // A wide, shallow cavity beside a channel.
  BiopixelTrap: (
    <>
      <path d="M7 4V24" />
      <path d="M4 4V24" />
      <path d="M7 7H24V21H7" />
      <path d="M11.5 11H19.5M11.5 14H19.5M11.5 17H19.5" strokeWidth="1" />
    </>
  ),
  // Fluid drawn as boxes: channels that meet.
  Layout: (
    <>
      <path d="M4 9H14V4" />
      <path d="M4 14H19V24" />
      <path d="M24 9H19V4" />
      <path d="M14 24V19H9V24" />
    </>
  ),
  Dish: (
    <>
      <circle cx="14" cy="14" r="9.5" />
      <circle cx="14" cy="14" r="6" strokeWidth="1" strokeDasharray="2 2.5" />
    </>
  ),
};

export function DeviceGlyph({ device }: { device: DeviceType }) {
  return (
    <span className="flex size-9 shrink-0 items-center justify-center rounded-control bg-accent-soft text-accent">
      <svg
        width="22"
        height="22"
        viewBox="0 0 28 28"
        fill="none"
        stroke="currentColor"
        strokeWidth="1.6"
        strokeLinecap="round"
        strokeLinejoin="round"
        aria-hidden
      >
        {drawings[device]}
      </svg>
    </span>
  );
}
