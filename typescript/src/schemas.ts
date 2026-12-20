// The JSON Schemas of the specification.

import model from "../../spec/v1alpha1/model.schema.json" with { type: "json" };
import run from "../../spec/v1alpha1/run.schema.json" with { type: "json" };
import type { Schema } from "./schema.ts";

export const modelSchema = model as unknown as Schema;
export const runSchema = run as unknown as Schema;
