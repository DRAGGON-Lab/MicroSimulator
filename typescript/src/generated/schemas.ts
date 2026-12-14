// Written by scripts/generate.ts from the schemas of spec/v1alpha1. Do not edit.

import type { Schema } from "../schema.ts";

export const modelSchema: Schema = {
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://microsimulator.org/spec/v1alpha1/model.schema.json",
  "title": "Model",
  "description": "What is computed: strains, a device, physical constants, and numerics.",
  "type": "object",
  "properties": {
    "apiVersion": {
      "const": "microsimulator.org/v1alpha1"
    },
    "kind": {
      "const": "Model"
    },
    "metadata": {
      "$ref": "#/$defs/metadata",
      "required": [
        "name"
      ]
    },
    "spec": {
      "$ref": "#/$defs/modelSpec",
      "default": {}
    },
    "status": {
      "type": "object"
    }
  },
  "required": [
    "apiVersion",
    "kind",
    "metadata"
  ],
  "additionalProperties": false,
  "$defs": {
    "real": {
      "description": "A binary32 number. A reader rounds the decimal text to the nearest binary64 and that to the nearest binary32.",
      "type": "number",
      "minimum": -3.4028234663852886e+38,
      "maximum": 3.4028234663852886e+38
    },
    "vec3": {
      "description": "Three reals: x, y, and z.",
      "type": "array",
      "items": {
        "$ref": "#/$defs/real"
      },
      "minItems": 3,
      "maxItems": 3
    },
    "name": {
      "type": "string",
      "minLength": 1
    },
    "uri": {
      "description": "An absolute URI.",
      "type": "string",
      "pattern": "^[A-Za-z][A-Za-z0-9+.-]*:[^\\s]+$"
    },
    "metadata": {
      "description": "Kubernetes object metadata. A reader keeps name, namespace, labels, and annotations, and accepts and drops the members a cluster fills in.",
      "type": "object",
      "properties": {
        "name": {
          "type": "string",
          "maxLength": 253,
          "pattern": "^[a-z0-9]([-a-z0-9]*[a-z0-9])?(\\.[a-z0-9]([-a-z0-9]*[a-z0-9])?)*$"
        },
        "namespace": {
          "type": "string",
          "maxLength": 63,
          "pattern": "^[a-z0-9]([-a-z0-9]*[a-z0-9])?$"
        },
        "labels": {
          "type": "object",
          "propertyNames": {
            "pattern": "^([a-z0-9]([-a-z0-9]*[a-z0-9])?(\\.[a-z0-9]([-a-z0-9]*[a-z0-9])?)*/)?[A-Za-z0-9]([-A-Za-z0-9_.]*[A-Za-z0-9])?$"
          },
          "additionalProperties": {
            "type": "string",
            "maxLength": 63,
            "pattern": "^([A-Za-z0-9]([-A-Za-z0-9_.]*[A-Za-z0-9])?)?$"
          }
        },
        "annotations": {
          "type": "object",
          "propertyNames": {
            "pattern": "^([a-z0-9]([-a-z0-9]*[a-z0-9])?(\\.[a-z0-9]([-a-z0-9]*[a-z0-9])?)*/)?[A-Za-z0-9]([-A-Za-z0-9_.]*[A-Za-z0-9])?$"
          },
          "additionalProperties": {
            "type": "string"
          }
        },
        "uid": {},
        "resourceVersion": {},
        "generation": {},
        "creationTimestamp": {},
        "deletionTimestamp": {},
        "deletionGracePeriodSeconds": {},
        "finalizers": {},
        "ownerReferences": {},
        "managedFields": {},
        "generateName": {},
        "selfLink": {}
      },
      "additionalProperties": false
    },
    "expression": {
      "description": "Arithmetic over signals, species, properties, and what a cell knows about itself. A comparison is 1 where it holds and 0 elsewhere.",
      "anyOf": [
        {
          "$ref": "#/$defs/real"
        },
        {
          "type": "object",
          "properties": {
            "signal": {
              "description": "The level of this signal where the cell is.",
              "type": "string"
            }
          },
          "required": [
            "signal"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "species": {
              "description": "The cell's level of this species.",
              "type": "string"
            }
          },
          "required": [
            "species"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "property": {
              "description": "The cell's value of this property.",
              "type": "string"
            }
          },
          "required": [
            "property"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "cell": {
              "type": "string",
              "enum": [
                "X",
                "Y",
                "Z",
                "Length",
                "Radius",
                "GrowthRate",
                "Type",
                "Volume",
                "SurfaceArea",
                "VolumeChangeRate"
              ]
            }
          },
          "required": [
            "cell"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "op": {
              "enum": [
                "Negate",
                "Exponential",
                "Logarithm"
              ]
            },
            "args": {
              "type": "array",
              "items": {
                "$ref": "#/$defs/expression"
              },
              "minItems": 1,
              "maxItems": 1
            }
          },
          "required": [
            "op",
            "args"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "op": {
              "enum": [
                "Add",
                "Subtract",
                "Multiply",
                "Divide",
                "Power",
                "Minimum",
                "Maximum",
                "Less",
                "LessEqual",
                "Greater",
                "GreaterEqual",
                "Equal"
              ]
            },
            "args": {
              "type": "array",
              "items": {
                "$ref": "#/$defs/expression"
              },
              "minItems": 2,
              "maxItems": 2
            }
          },
          "required": [
            "op",
            "args"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "op": {
              "const": "Select"
            },
            "args": {
              "type": "array",
              "items": {
                "$ref": "#/$defs/expression"
              },
              "minItems": 3,
              "maxItems": 3
            }
          },
          "required": [
            "op",
            "args"
          ],
          "additionalProperties": false
        }
      ]
    },
    "distribution": {
      "description": "A random quantity. A draw outside minimum and maximum takes the bound.",
      "oneOf": [
        {
          "type": "object",
          "properties": {
            "type": {
              "const": "Constant"
            },
            "value": {
              "$ref": "#/$defs/real"
            },
            "minimum": {
              "$ref": "#/$defs/real"
            },
            "maximum": {
              "$ref": "#/$defs/real"
            }
          },
          "required": [
            "type",
            "value"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "type": {
              "const": "Uniform"
            },
            "lower": {
              "$ref": "#/$defs/real"
            },
            "upper": {
              "$ref": "#/$defs/real"
            },
            "minimum": {
              "$ref": "#/$defs/real"
            },
            "maximum": {
              "$ref": "#/$defs/real"
            }
          },
          "required": [
            "type",
            "lower",
            "upper"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "type": {
              "const": "Normal"
            },
            "mean": {
              "$ref": "#/$defs/real"
            },
            "deviation": {
              "description": "The standard deviation.",
              "$ref": "#/$defs/real"
            },
            "minimum": {
              "$ref": "#/$defs/real"
            },
            "maximum": {
              "$ref": "#/$defs/real"
            }
          },
          "required": [
            "type",
            "mean",
            "deviation"
          ],
          "additionalProperties": false
        }
      ]
    },
    "founder": {
      "type": "object",
      "description": "A cell the model starts with.",
      "properties": {
        "position": {
          "description": "The cell's center.",
          "$ref": "#/$defs/vec3",
          "default": [
            0,
            0,
            0
          ]
        },
        "direction": {
          "description": "The cell's axis.",
          "$ref": "#/$defs/vec3",
          "default": [
            1,
            0,
            0
          ]
        },
        "length": {
          "description": "The length of the cell's cylinder, between its end caps.",
          "$ref": "#/$defs/real",
          "default": 3.5
        },
        "radius": {
          "description": "The cell's radius. Absent, the cell takes its strain's.",
          "$ref": "#/$defs/real",
          "exclusiveMinimum": 0
        },
        "fixed": {
          "description": "A fixed cell grows and exchanges, and mechanics do not move it.",
          "type": "boolean",
          "default": false
        },
        "species": {
          "description": "Levels this founder starts with, in place of its strain's. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/real"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "properties": {
          "description": "Property values this founder starts with. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/real"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        }
      },
      "additionalProperties": false
    },
    "transition": {
      "type": "object",
      "description": "What makes a cell of this strain become a cell of another: contact with the listed neighbors, or a condition. Exactly one of the two is stated.",
      "properties": {
        "target": {
          "description": "The strain the cell becomes.",
          "$ref": "#/$defs/name"
        },
        "neighbors": {
          "description": "The strains whose touch can change the cell.",
          "type": "array",
          "items": {
            "$ref": "#/$defs/name"
          },
          "default": []
        },
        "probability": {
          "description": "The chance, per step and per touching neighbor, that the cell changes.",
          "$ref": "#/$defs/real",
          "minimum": 0,
          "maximum": 1,
          "default": 0
        },
        "condition": {
          "description": "The cell changes when this is not zero.",
          "$ref": "#/$defs/expression"
        }
      },
      "required": [
        "target"
      ],
      "additionalProperties": false
    },
    "strain": {
      "type": "object",
      "description": "A kind of cell and what it does.",
      "properties": {
        "name": {
          "$ref": "#/$defs/name"
        },
        "radius": {
          "description": "The radius of a founder that states none.",
          "$ref": "#/$defs/real",
          "exclusiveMinimum": 0,
          "default": 0.5
        },
        "growth": {
          "description": "The elongation rate of a cell, per unit time, as a fraction of its length.",
          "$ref": "#/$defs/expression"
        },
        "expression": {
          "description": "The rate of change of each intracellular species. Growth dilutes it besides. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/expression"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "exchange": {
          "description": "The amount per unit time each cell adds to a signal. Uptake is negative. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/expression"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "degradation": {
          "description": "The rate, per unit time and per unit of the signal, at which a cell's biomass removes a signal from the medium it sits in. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/expression"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "assignment": {
          "description": "Species held at a value after every step, in place of a rate. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/expression"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "divisionLength": {
          "description": "A cell divides on reaching a length drawn afresh for every cell.",
          "$ref": "#/$defs/distribution"
        },
        "addsLength": {
          "description": "The drawn division length is what the cell grows by after its birth.",
          "type": "boolean",
          "default": false
        },
        "divisionCondition": {
          "description": "A cell divides when this is not zero.",
          "$ref": "#/$defs/expression"
        },
        "inheritance": {
          "description": "Each daughter takes the parent's level of a species times a draw. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/distribution"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "partitions": {
          "description": "Groups of properties that are whole counts: each is doubled and the copies dealt at random between the daughters.",
          "type": "array",
          "items": {
            "type": "array",
            "items": {
              "$ref": "#/$defs/name"
            },
            "minItems": 1
          },
          "default": []
        },
        "anchors": {
          "description": "When a fixed cell divides, the daughter nearer the place its lineage was first fixed stays fixed and the other is released.",
          "type": "boolean",
          "default": false
        },
        "death": {
          "description": "A cell leaves the model when this is not zero.",
          "$ref": "#/$defs/expression"
        },
        "transitions": {
          "type": "array",
          "items": {
            "$ref": "#/$defs/transition"
          },
          "default": []
        },
        "initialSpecies": {
          "description": "The level of a species in a founder that states none. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/distribution"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "initialProperties": {
          "description": "The value of a property in a founder that states none. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/distribution"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "founders": {
          "type": "array",
          "items": {
            "$ref": "#/$defs/founder"
          },
          "default": []
        },
        "divisionOrientation": {
          "$ref": "#/$defs/divisionOrientation"
        }
      },
      "required": [
        "name"
      ],
      "additionalProperties": false
    },
    "port": {
      "type": "object",
      "description": "An opening in one side of a layout.",
      "properties": {
        "side": {
          "type": "string",
          "enum": [
            "XLower",
            "XUpper",
            "YLower",
            "YUpper",
            "ZLower",
            "ZUpper"
          ],
          "default": "YLower"
        },
        "low": {
          "description": "Where the opening starts along its side.",
          "$ref": "#/$defs/real"
        },
        "high": {
          "description": "Where the opening ends along its side.",
          "$ref": "#/$defs/real"
        },
        "speed": {
          "description": "The mean speed through the port, positive into the device. Absent, the port holds its pressure.",
          "$ref": "#/$defs/real"
        },
        "pressure": {
          "$ref": "#/$defs/real",
          "default": 0
        },
        "schedule": {
          "description": "How the speed the port carries, or the pressure it holds, changes over model time. The port has its stated value until the first time, and each listed value from its time.",
          "type": "object",
          "properties": {
            "times": {
              "description": "Strictly increasing.",
              "type": "array",
              "items": {
                "$ref": "#/$defs/real"
              },
              "default": []
            },
            "values": {
              "description": "One for each time.",
              "type": "array",
              "items": {
                "$ref": "#/$defs/real"
              },
              "default": []
            },
            "ramp": {
              "description": "Varies the value linearly from each listed value to the next.",
              "type": "boolean",
              "default": false
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "reservoir": {
          "description": "The reservoir the port opens onto, by name. The media just outside the port are then the reservoir's, and what the port carries enters or leaves the reservoir.",
          "$ref": "#/$defs/name"
        },
        "media": {
          "description": "The concentration of each named signal just outside the port. Names are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "value": {
                "$ref": "#/$defs/real"
              }
            },
            "required": [
              "name",
              "value"
            ],
            "additionalProperties": false
          },
          "default": []
        }
      },
      "required": [
        "low",
        "high"
      ],
      "additionalProperties": false
    },
    "device": {
      "description": "Where the cells live.",
      "oneOf": [
        {
          "type": "object",
          "description": "Walls stated one by one, around an optional lattice for signals.",
          "properties": {
            "type": {
              "const": "Chamber"
            },
            "planes": {
              "type": "array",
              "items": {
                "type": "object",
                "properties": {
                  "point": {
                    "$ref": "#/$defs/vec3",
                    "default": [
                      0,
                      0,
                      0
                    ]
                  },
                  "inwardNormal": {
                    "$ref": "#/$defs/vec3",
                    "default": [
                      0,
                      1,
                      0
                    ]
                  },
                  "coefficient": {
                    "description": "A positive coefficient of the wall's constraint.",
                    "$ref": "#/$defs/real",
                    "exclusiveMinimum": 0,
                    "default": 1
                  }
                },
                "additionalProperties": false
              },
              "default": []
            },
            "spheres": {
              "type": "array",
              "items": {
                "type": "object",
                "properties": {
                  "center": {
                    "$ref": "#/$defs/vec3",
                    "default": [
                      0,
                      0,
                      0
                    ]
                  },
                  "radius": {
                    "$ref": "#/$defs/real",
                    "default": 1
                  },
                  "allowedRegion": {
                    "description": "The side of the surface that cells are kept on.",
                    "type": "string",
                    "enum": [
                      "Outside",
                      "Inside"
                    ],
                    "default": "Outside"
                  },
                  "coefficient": {
                    "description": "A positive coefficient of the wall's constraint.",
                    "$ref": "#/$defs/real",
                    "exclusiveMinimum": 0,
                    "default": 1
                  }
                },
                "additionalProperties": false
              },
              "default": []
            },
            "boxes": {
              "type": "array",
              "items": {
                "type": "object",
                "properties": {
                  "center": {
                    "$ref": "#/$defs/vec3",
                    "default": [
                      0,
                      0,
                      0
                    ]
                  },
                  "halfExtents": {
                    "$ref": "#/$defs/vec3",
                    "default": [
                      1,
                      1,
                      1
                    ]
                  },
                  "allowedRegion": {
                    "description": "The side of the surface that cells are kept on.",
                    "type": "string",
                    "enum": [
                      "Outside",
                      "Inside"
                    ],
                    "default": "Outside"
                  },
                  "coefficient": {
                    "description": "A positive coefficient of the wall's constraint.",
                    "$ref": "#/$defs/real",
                    "exclusiveMinimum": 0,
                    "default": 1
                  }
                },
                "additionalProperties": false
              },
              "default": []
            },
            "cylinders": {
              "type": "array",
              "items": {
                "type": "object",
                "properties": {
                  "center": {
                    "$ref": "#/$defs/vec3",
                    "default": [
                      0,
                      0,
                      0
                    ]
                  },
                  "radius": {
                    "$ref": "#/$defs/real",
                    "default": 1
                  },
                  "halfHeight": {
                    "$ref": "#/$defs/real",
                    "default": 1
                  },
                  "allowedRegion": {
                    "description": "The side of the surface that cells are kept on.",
                    "type": "string",
                    "enum": [
                      "Outside",
                      "Inside"
                    ],
                    "default": "Outside"
                  },
                  "coefficient": {
                    "description": "A positive coefficient of the wall's constraint.",
                    "$ref": "#/$defs/real",
                    "exclusiveMinimum": 0,
                    "default": 1
                  }
                },
                "additionalProperties": false
              },
              "default": []
            },
            "lattice": {
              "type": "object",
              "description": "The lattice the chamber's signals live on. Absent, the chamber carries no signal lattice of its own.",
              "properties": {
                "origin": {
                  "$ref": "#/$defs/vec3",
                  "default": [
                    0,
                    0,
                    0
                  ]
                },
                "shape": {
                  "description": "The number of sites along x, y, and z.",
                  "type": "array",
                  "items": {
                    "type": "integer",
                    "minimum": 1,
                    "maximum": 4294967295
                  },
                  "minItems": 3,
                  "maxItems": 3
                },
                "spacing": {
                  "$ref": "#/$defs/vec3",
                  "default": [
                    1,
                    1,
                    1
                  ]
                }
              },
              "required": [
                "shape"
              ],
              "additionalProperties": false
            },
            "wallsBlockSignals": {
              "description": "Lattice sites inside a box or cylinder that keeps cells out are solid.",
              "type": "boolean",
              "default": false
            },
            "yFlowFaces": {
              "description": "The lower and upper y faces hold each medium's inlet and outlet concentrations, and flow runs between them.",
              "type": "boolean",
              "default": false
            }
          },
          "required": [
            "type"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "description": "An open-sided cell trap beside a straight flow channel.",
          "properties": {
            "type": {
              "const": "TrapChannel"
            },
            "trap": {
              "description": "The trap's depth, width, and height.",
              "$ref": "#/$defs/vec3",
              "default": [
                40,
                20,
                1.5
              ]
            },
            "channelWidth": {
              "$ref": "#/$defs/real",
              "default": 20
            },
            "channelLength": {
              "description": "Absent, the channel is six trap widths long.",
              "$ref": "#/$defs/real",
              "exclusiveMinimum": 0
            },
            "wallThickness": {
              "$ref": "#/$defs/real",
              "default": 2
            }
          },
          "required": [
            "type"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "description": "A shallow monolayer cavity beside a tall channel.",
          "properties": {
            "type": {
              "const": "BiopixelTrap"
            },
            "trapDepth": {
              "$ref": "#/$defs/real",
              "default": 85
            },
            "trapWidth": {
              "$ref": "#/$defs/real",
              "default": 100
            },
            "trapHeight": {
              "$ref": "#/$defs/real",
              "default": 1.65
            },
            "channelWidth": {
              "$ref": "#/$defs/real",
              "default": 100
            },
            "channelHeight": {
              "$ref": "#/$defs/real",
              "default": 10
            },
            "channelLength": {
              "$ref": "#/$defs/real",
              "default": 300
            },
            "wallThickness": {
              "$ref": "#/$defs/real",
              "default": 10
            }
          },
          "required": [
            "type"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "description": "Fluid drawn as boxes on a common floor, such as a window of a chip design.",
          "properties": {
            "type": {
              "const": "Layout"
            },
            "boxes": {
              "description": "Boxes of fluid standing on the floor at z = 0.",
              "type": "array",
              "items": {
                "type": "object",
                "properties": {
                  "low": {
                    "$ref": "#/$defs/vec3"
                  },
                  "high": {
                    "$ref": "#/$defs/vec3"
                  }
                },
                "required": [
                  "low",
                  "high"
                ],
                "additionalProperties": false
              },
              "minItems": 1
            },
            "size": {
              "description": "The extent of the window in x and y.",
              "type": "array",
              "items": {
                "$ref": "#/$defs/real"
              },
              "minItems": 2,
              "maxItems": 2
            },
            "inlet": {
              "description": "The face media enters through when there are no ports.",
              "type": "string",
              "enum": [
                "XLower",
                "XUpper",
                "YLower",
                "YUpper",
                "ZLower",
                "ZUpper"
              ],
              "default": "YLower"
            },
            "wallThickness": {
              "$ref": "#/$defs/real",
              "default": 10
            },
            "ports": {
              "type": "array",
              "items": {
                "$ref": "#/$defs/port"
              },
              "default": []
            },
            "resolvedFlow": {
              "description": "Solves the resolved Stokes flow through the ports in place of the shallow depth-averaged flow.",
              "type": "boolean",
              "default": false
            }
          },
          "required": [
            "type",
            "boxes",
            "size"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "description": "A cylinder about the z axis that holds the cells inside it.",
          "properties": {
            "type": {
              "const": "Dish"
            },
            "radius": {
              "$ref": "#/$defs/real",
              "default": 30
            },
            "height": {
              "$ref": "#/$defs/real",
              "default": 2
            },
            "center": {
              "$ref": "#/$defs/vec3",
              "default": [
                0,
                0,
                0
              ]
            }
          },
          "required": [
            "type"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "description": "A floor at z = 0 with open space above it.",
          "properties": {
            "type": {
              "const": "Substrate"
            }
          },
          "required": [
            "type"
          ],
          "additionalProperties": false
        }
      ]
    },
    "medium": {
      "type": "object",
      "description": "How the medium carries one signal.",
      "properties": {
        "signal": {
          "$ref": "#/$defs/name"
        },
        "diffusion": {
          "$ref": "#/$defs/real",
          "minimum": 0,
          "default": 0
        },
        "inlet": {
          "description": "The concentration entering with the media, as a function of model time.",
          "type": "object",
          "properties": {
            "initial": {
              "description": "The concentration until the first listed time.",
              "$ref": "#/$defs/real",
              "default": 0
            },
            "times": {
              "description": "Strictly increasing.",
              "type": "array",
              "items": {
                "$ref": "#/$defs/real"
              },
              "default": []
            },
            "values": {
              "description": "One concentration per time.",
              "type": "array",
              "items": {
                "$ref": "#/$defs/real"
              },
              "default": []
            },
            "ramp": {
              "description": "The concentration varies linearly from each listed value to the next.",
              "type": "boolean",
              "default": false
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "outlet": {
          "description": "The concentration held just outside the device's outlet.",
          "$ref": "#/$defs/real",
          "default": 0
        },
        "initial": {
          "description": "The concentration the fluid starts at.",
          "$ref": "#/$defs/real",
          "default": 0
        }
      },
      "required": [
        "signal"
      ],
      "additionalProperties": false
    },
    "environment": {
      "type": "object",
      "properties": {
        "device": {
          "$ref": "#/$defs/device",
          "default": {
            "type": "Substrate"
          }
        },
        "fluid": {
          "description": "The liquid the device carries.",
          "type": "object",
          "properties": {
            "viscosity": {
              "description": "Dynamic viscosity in Pa·s. The default is water at 20 °C.",
              "$ref": "#/$defs/real",
              "exclusiveMinimum": 0,
              "default": 0.001
            },
            "density": {
              "description": "Density in kg/m³. Zero leaves inertia out of the flow.",
              "$ref": "#/$defs/real",
              "minimum": 0,
              "default": 0
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "surface": {
          "description": "What the device's walls, floor, and roof are to a cell they press on.",
          "type": "object",
          "properties": {
            "friction": {
              "description": "The friction of a surface on a cell it presses on: a force per unit speed, per unit of the cell's length, and per unit of the force the surface presses with. A wall presses on a cell that overlaps it, as a floor and a roof closer together than a cell is wide do. Zero is a surface that only keeps cells out.",
              "$ref": "#/$defs/real",
              "minimum": 0,
              "default": 0
            },
            "adhesion": {
              "description": "How the poles of cells stick to the surface. A pole within reach of a wall binds links to it, and each link lets go at a rate that rises with the force it carries. The links of a pole hold its end where it was when the first of them bound.",
              "type": "object",
              "properties": {
                "strength": {
                  "description": "The most force one link carries, in pN. A group of links pulled that hard gives way and lets go. Zero is no adhesion.",
                  "$ref": "#/$defs/real",
                  "minimum": 0,
                  "default": 0
                },
                "stiffness": {
                  "description": "The force of one link per unit of its stretch, in pN per unit length.",
                  "$ref": "#/$defs/real",
                  "exclusiveMinimum": 0,
                  "default": 100
                },
                "reach": {
                  "description": "How far the surface of a pole may be from a wall and still bind to it.",
                  "$ref": "#/$defs/real",
                  "minimum": 0,
                  "default": 0.05
                },
                "bindingRate": {
                  "description": "The rate at which a free site of a pole within reach binds, per unit time.",
                  "$ref": "#/$defs/real",
                  "minimum": 0,
                  "default": 0
                },
                "unbindingRate": {
                  "description": "The rate at which a link that carries no force lets go, per unit time.",
                  "$ref": "#/$defs/real",
                  "minimum": 0,
                  "default": 0
                },
                "forceScale": {
                  "description": "The force that multiplies a link's rate of letting go by e, in pN. Zero is a rate that does not depend on force.",
                  "$ref": "#/$defs/real",
                  "minimum": 0,
                  "default": 0
                },
                "sites": {
                  "description": "The links a pole can hold on each supporting surface.",
                  "type": "integer",
                  "minimum": 1,
                  "maximum": 65535,
                  "default": 1
                }
              },
              "additionalProperties": false,
              "default": {}
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "flowSpeed": {
          "description": "The mean speed of the media through the device.",
          "$ref": "#/$defs/real",
          "default": 0
        },
        "reservoirs": {
          "description": "Well-mixed volumes of liquid outside the device, behind its ports. Reservoirs are unique by name.",
          "type": "array",
          "items": {
            "type": "object",
            "properties": {
              "name": {
                "$ref": "#/$defs/name"
              },
              "volume": {
                "description": "In cubic micrometers.",
                "$ref": "#/$defs/real",
                "exclusiveMinimum": 0
              },
              "initial": {
                "description": "The concentration of each named signal the reservoir starts with.",
                "type": "array",
                "items": {
                  "type": "object",
                  "properties": {
                    "name": {
                      "$ref": "#/$defs/name"
                    },
                    "value": {
                      "$ref": "#/$defs/real"
                    }
                  },
                  "required": [
                    "name",
                    "value"
                  ],
                  "additionalProperties": false
                },
                "default": []
              },
              "feedFlow": {
                "description": "The volume the feed brings in per unit of time.",
                "$ref": "#/$defs/real",
                "minimum": 0,
                "default": 0
              },
              "feed": {
                "description": "The concentration of each named signal in the feed.",
                "type": "array",
                "items": {
                  "type": "object",
                  "properties": {
                    "name": {
                      "$ref": "#/$defs/name"
                    },
                    "value": {
                      "$ref": "#/$defs/real"
                    }
                  },
                  "required": [
                    "name",
                    "value"
                  ],
                  "additionalProperties": false
                },
                "default": []
              }
            },
            "required": [
              "name",
              "volume"
            ],
            "additionalProperties": false
          },
          "default": []
        },
        "media": {
          "description": "The signals the medium carries. Signals are unique within the list, and their order is kept.",
          "type": "array",
          "items": {
            "$ref": "#/$defs/medium"
          },
          "default": []
        },
        "removal": {
          "description": "Cells for which this is not zero leave the model.",
          "$ref": "#/$defs/expression"
        }
      },
      "additionalProperties": false
    },
    "mechanics": {
      "type": "object",
      "description": "Loads are forces in units of drag times length squared per time.",
      "properties": {
        "enabled": {
          "description": "Whether cells push on each other and on the walls while they grow.",
          "type": "boolean",
          "default": true
        },
        "contactStiffness": {
          "description": "Contact force per unit of overlap.",
          "$ref": "#/$defs/real",
          "default": 10000
        },
        "wallStiffness": {
          "description": "Force per unit of a cell's overlap with a wall. The default is the stiffness of a cell pressed against a rigid wall, twice that of two cells against each other.",
          "$ref": "#/$defs/real",
          "default": 20000
        },
        "pairResistance": {
          "description": "Tangential resistance per loaded cell pair, in pN times model time per micrometre.",
          "$ref": "#/$defs/real",
          "default": 0
        },
        "roofModulus": {
          "description": "Young’s modulus of the upper half-space in pN per square micrometre. Zero disables roof mechanics.",
          "$ref": "#/$defs/real",
          "default": 0
        },
        "roofPoissonRatio": {
          "description": "Poisson ratio of the upper half-space, greater than -1 and at most 0.5.",
          "$ref": "#/$defs/real",
          "default": 0.5
        },
        "roofFootprint": {
          "description": "Gaussian contact footprint standard deviation in micrometres.",
          "$ref": "#/$defs/real",
          "default": 0.25
        },
        "roofFriction": {
          "description": "Pressure-dependent tangential friction of the upper plane.",
          "$ref": "#/$defs/real",
          "default": 0
        },
        "axialStiffness": {
          "description": "The axial load that would press a cell's length to nothing if its length went on yielding in proportion, in pN: the stiffness of the cell's wall times its cross-section. A cell under an axial load F is shorter than its length at rest by the fraction F over this.",
          "$ref": "#/$defs/real",
          "default": 1000000
        },
        "load": {
          "description": "How a cell's elongation responds to the axial load its contacts put on it.",
          "type": "object",
          "properties": {
            "type": {
              "type": "string",
              "enum": [
                "None",
                "Exponential",
                "Linear"
              ],
              "default": "None"
            },
            "sensitivity": {
              "$ref": "#/$defs/real",
              "default": 0
            },
            "freeLoad": {
              "$ref": "#/$defs/real",
              "default": 0
            },
            "stallLoad": {
              "$ref": "#/$defs/real",
              "default": 1
            }
          },
          "additionalProperties": false,
          "default": {}
        }
      },
      "additionalProperties": false
    },
    "numerics": {
      "type": "object",
      "description": "The discretization the model is computed with.",
      "properties": {
        "timeStep": {
          "description": "The time step the model is meant to be advanced by.",
          "$ref": "#/$defs/real",
          "exclusiveMinimum": 0
        },
        "lattice": {
          "type": "object",
          "properties": {
            "spacing": {
              "description": "The spacing of the signal lattice. Absent, the device sets it.",
              "$ref": "#/$defs/vec3"
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "signals": {
          "type": "object",
          "properties": {
            "integration": {
              "type": "string",
              "enum": [
                "ForwardEuler",
                "CrankNicolson",
                "BackwardEuler"
              ],
              "default": "BackwardEuler"
            },
            "advection": {
              "type": "string",
              "enum": [
                "Upwind",
                "VanLeer"
              ],
              "default": "Upwind"
            },
            "solver": {
              "type": "object",
              "properties": {
                "maxIterations": {
                  "type": "integer",
                  "minimum": 1,
                  "maximum": 4294967295,
                  "default": 10000
                },
                "absoluteTolerance": {
                  "$ref": "#/$defs/real",
                  "default": 1e-7
                },
                "relativeTolerance": {
                  "$ref": "#/$defs/real",
                  "default": 0.00001
                }
              },
              "additionalProperties": false,
              "default": {}
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "contact": {
          "description": "The contact solve. It has no effect in a model whose mechanics are disabled.",
          "type": "object",
          "properties": {
            "overlapTolerance": {
              "$ref": "#/$defs/real",
              "default": 0.001
            },
            "candidateMargin": {
              "$ref": "#/$defs/real",
              "default": 0.1
            },
            "maxOverlapRecovery": {
              "$ref": "#/$defs/real",
              "default": 0.05
            },
            "maxGrowthFraction": {
              "$ref": "#/$defs/real",
              "default": 0.25
            },
            "maxIterations": {
              "type": "integer",
              "minimum": 0,
              "maximum": 4294967295,
              "default": 20000
            },
            "maxRefinements": {
              "type": "integer",
              "minimum": 0,
              "maximum": 4294967295,
              "default": 10
            },
            "maxStepHalvings": {
              "type": "integer",
              "minimum": 0,
              "maximum": 4294967295,
              "default": 12
            },
            "parallelSineThreshold": {
              "$ref": "#/$defs/real",
              "default": 0.1
            },
            "contactDegeneracyEpsilon": {
              "$ref": "#/$defs/real",
              "default": 0.000001
            },
            "constraintDegeneracyEpsilon": {
              "$ref": "#/$defs/real",
              "default": 0.000001
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "flow": {
          "type": "object",
          "properties": {
            "resolveInterval": {
              "description": "Re-solves the flow around the colony every this many steps. Zero leaves the flow as it was first solved.",
              "type": "integer",
              "minimum": 0,
              "maximum": 9007199254740991,
              "default": 0
            },
            "tolerance": {
              "$ref": "#/$defs/real",
              "default": 0.000001
            },
            "maxIterations": {
              "type": "integer",
              "minimum": 1,
              "maximum": 4294967295,
              "default": 50000
            },
            "portTolerance": {
              "description": "The tolerance of the flow through a layout's ports.",
              "$ref": "#/$defs/real",
              "default": 0.000001
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "degradation": {
          "type": "object",
          "properties": {
            "interval": {
              "description": "Refreshes what the cells degrade every this many steps.",
              "type": "integer",
              "minimum": 1,
              "maximum": 9007199254740991,
              "default": 1
            }
          },
          "additionalProperties": false,
          "default": {}
        }
      },
      "additionalProperties": false
    },
    "author": {
      "type": "object",
      "properties": {
        "givenName": {
          "type": "string"
        },
        "familyName": {
          "$ref": "#/$defs/name"
        },
        "orcid": {
          "type": "string",
          "pattern": "^https://orcid\\.org/\\d{4}-\\d{4}-\\d{4}-\\d{3}[\\dX]$"
        },
        "affiliation": {
          "type": "string"
        }
      },
      "required": [
        "familyName"
      ],
      "additionalProperties": false
    },
    "about": {
      "type": "object",
      "description": "Who made the model and under what terms.",
      "properties": {
        "authors": {
          "type": "array",
          "items": {
            "$ref": "#/$defs/author"
          }
        },
        "license": {
          "description": "An SPDX license identifier or expression.",
          "type": "string",
          "pattern": "^[A-Za-z0-9.+() -]*$"
        },
        "citations": {
          "description": "Publications that describe the model.",
          "type": "array",
          "items": {
            "$ref": "#/$defs/uri"
          }
        },
        "derivedFrom": {
          "description": "Models this one was made from.",
          "type": "array",
          "items": {
            "$ref": "#/$defs/uri"
          }
        },
        "created": {
          "type": "string",
          "format": "date-time"
        },
        "modified": {
          "type": "string",
          "format": "date-time"
        },
        "generator": {
          "description": "The tool that wrote the document.",
          "type": "string"
        }
      },
      "additionalProperties": false
    },
    "reference": {
      "type": "object",
      "description": "A link from the model, or from something it names, to an outside resource.",
      "properties": {
        "subject": {
          "oneOf": [
            {
              "type": "object",
              "properties": {
                "type": {
                  "const": "Model"
                }
              },
              "required": [
                "type"
              ],
              "additionalProperties": false
            },
            {
              "type": "object",
              "properties": {
                "type": {
                  "enum": [
                    "Strain",
                    "Signal",
                    "Species",
                    "Property"
                  ]
                },
                "name": {
                  "$ref": "#/$defs/name"
                }
              },
              "required": [
                "type",
                "name"
              ],
              "additionalProperties": false
            }
          ]
        },
        "qualifier": {
          "description": "A BioModels qualifier.",
          "type": "string",
          "enum": [
            "bqbiol:encodes",
            "bqbiol:hasPart",
            "bqbiol:hasProperty",
            "bqbiol:hasTaxon",
            "bqbiol:hasVersion",
            "bqbiol:is",
            "bqbiol:isDescribedBy",
            "bqbiol:isEncodedBy",
            "bqbiol:isHomologTo",
            "bqbiol:isPartOf",
            "bqbiol:isPropertyOf",
            "bqbiol:isVersionOf",
            "bqbiol:occursIn",
            "bqmodel:hasInstance",
            "bqmodel:is",
            "bqmodel:isDerivedFrom",
            "bqmodel:isDescribedBy",
            "bqmodel:isInstanceOf"
          ]
        },
        "resource": {
          "$ref": "#/$defs/uri"
        }
      },
      "required": [
        "subject",
        "qualifier",
        "resource"
      ],
      "additionalProperties": false
    },
    "modelSpec": {
      "type": "object",
      "properties": {
        "title": {
          "description": "The model's name for people. Absent, it is the resource name.",
          "type": "string",
          "minLength": 1
        },
        "description": {
          "type": "string"
        },
        "units": {
          "description": "UCUM codes of the units the model's quantities are in.",
          "type": "object",
          "properties": {
            "length": {
              "const": "um",
              "default": "um"
            },
            "time": {
              "description": "The physical duration of one unit of model time.",
              "type": "string",
              "enum": [
                "s",
                "min",
                "h"
              ],
              "default": "min"
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "about": {
          "$ref": "#/$defs/about"
        },
        "references": {
          "type": "array",
          "items": {
            "$ref": "#/$defs/reference"
          }
        },
        "extensions": {
          "description": "Extension data, keyed by extension name.",
          "type": "object"
        },
        "extensionsRequired": {
          "description": "Extensions a reader must implement to run the model.",
          "type": "array",
          "items": {
            "$ref": "#/$defs/name"
          },
          "uniqueItems": true
        },
        "strains": {
          "description": "Strain names are unique, and the order of strains is kept.",
          "type": "array",
          "items": {
            "$ref": "#/$defs/strain"
          },
          "default": []
        },
        "environment": {
          "$ref": "#/$defs/environment",
          "default": {}
        },
        "mechanics": {
          "$ref": "#/$defs/mechanics",
          "default": {}
        },
        "flowFeedback": {
          "description": "How the cells and the device's flow act on each other each time the flow is re-solved.",
          "type": "object",
          "properties": {
            "hindrance": {
              "description": "How crowding raises the fluid's drag on a cell: a sphere's by the factor 1 + hindrance f / (1 - f)^3 at the volume fraction f of cells around it, and a rod's by that addition on the sphere of its own volume, times up to 1.13 along its axis and 1.72 across it. Zero leaves crowding out.",
              "$ref": "#/$defs/real",
              "minimum": 0,
              "default": 10
            },
            "maxVolumeFraction": {
              "$ref": "#/$defs/real",
              "default": 0.9,
              "description": "The volume fraction the crowding factor is capped at."
            },
            "averagingRadius": {
              "description": "The radius each cell's drag and force are spread over.",
              "$ref": "#/$defs/real",
              "default": 4
            },
            "couplingTolerance": {
              "description": "The flow is solved again once what the cells exert on it has changed by this share since it was last solved. Zero solves it only at the interval.",
              "$ref": "#/$defs/real",
              "minimum": 0,
              "default": 0
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "degradation": {
          "type": "object",
          "properties": {
            "averagingRadius": {
              "$ref": "#/$defs/real",
              "exclusiveMinimum": 0,
              "default": 4
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "numerics": {
          "$ref": "#/$defs/numerics",
          "default": {}
        },
        "divisionOrientation": {
          "description": "The turn every strain takes at division unless it states its own.",
          "$ref": "#/$defs/divisionOrientation",
          "default": {
            "type": "Planar",
            "angle": {
              "type": "Uniform",
              "lower": -0.001,
              "upper": 0.001
            },
            "axis": [
              0,
              0,
              1
            ]
          }
        }
      },
      "additionalProperties": false
    },
    "divisionOrientation": {
      "description": "The turn at division, in radians. Each daughter draws independently.",
      "oneOf": [
        {
          "type": "object",
          "properties": {
            "type": {
              "const": "Exact"
            }
          },
          "required": [
            "type"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "type": {
              "const": "Planar"
            },
            "angle": {
              "$ref": "#/$defs/distribution"
            },
            "axis": {
              "$ref": "#/$defs/vec3"
            }
          },
          "required": [
            "type",
            "angle",
            "axis"
          ],
          "additionalProperties": false
        },
        {
          "type": "object",
          "properties": {
            "type": {
              "const": "Isotropic"
            },
            "angle": {
              "$ref": "#/$defs/distribution"
            }
          },
          "required": [
            "type",
            "angle"
          ],
          "additionalProperties": false
        }
      ]
    }
  }
};

export const runSchema: Schema = {
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://microsimulator.org/spec/v1alpha1/run.schema.json",
  "title": "Run",
  "description": "One execution of a model.",
  "type": "object",
  "properties": {
    "apiVersion": {
      "const": "microsimulator.org/v1alpha1"
    },
    "kind": {
      "const": "Run"
    },
    "metadata": {
      "$ref": "model.schema.json#/$defs/metadata",
      "required": [
        "name"
      ]
    },
    "spec": {
      "type": "object",
      "properties": {
        "modelRef": {
          "type": "object",
          "description": "The resource name of the model to run.",
          "properties": {
            "name": {
              "type": "string",
              "maxLength": 253,
              "pattern": "^[a-z0-9]([-a-z0-9]*[a-z0-9])?(\\.[a-z0-9]([-a-z0-9]*[a-z0-9])?)*$"
            }
          },
          "required": [
            "name"
          ],
          "additionalProperties": false
        },
        "model": {
          "type": "object",
          "description": "The model to run, held inline. Its name, when absent, is the run's.",
          "properties": {
            "metadata": {
              "$ref": "model.schema.json#/$defs/metadata"
            },
            "spec": {
              "$ref": "model.schema.json#/$defs/modelSpec",
              "default": {}
            }
          },
          "additionalProperties": false
        },
        "seed": {
          "description": "The seed of every random draw, an unsigned 64-bit integer in decimal.",
          "type": "string",
          "pattern": "^(0|[1-9][0-9]{0,19})$",
          "default": "0"
        },
        "timeStep": {
          "description": "Overrides the model's time step.",
          "$ref": "model.schema.json#/$defs/real",
          "exclusiveMinimum": 0
        },
        "stop": {
          "type": "object",
          "description": "The run ends at the first of these it reaches.",
          "properties": {
            "steps": {
              "type": "integer",
              "minimum": 0,
              "maximum": 9007199254740991
            },
            "cellCount": {
              "type": "integer",
              "minimum": 1,
              "maximum": 9007199254740991
            }
          },
          "additionalProperties": false
        },
        "backend": {
          "type": "object",
          "properties": {
            "type": {
              "type": "string",
              "enum": [
                "CPU",
                "Metal",
                "CUDA"
              ],
              "default": "CPU"
            },
            "deviceIndex": {
              "type": "integer",
              "minimum": 0,
              "maximum": 4294967295,
              "default": 0
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "checkpoint": {
          "type": "object",
          "properties": {
            "every": {
              "description": "Writes a checkpoint every this many steps. Zero writes only the last.",
              "type": "integer",
              "minimum": 0,
              "maximum": 9007199254740991,
              "default": 0
            }
          },
          "additionalProperties": false,
          "default": {}
        },
        "output": {
          "type": "object",
          "properties": {
            "path": {
              "description": "Where checkpoints go. A relative path is relative to the document.",
              "type": "string",
              "minLength": 1
            }
          },
          "required": [
            "path"
          ],
          "additionalProperties": false
        },
        "reservedCapacity": {
          "description": "Cells the model holds before its storage grows.",
          "type": "integer",
          "minimum": 0,
          "maximum": 9007199254740991,
          "default": 0
        }
      },
      "oneOf": [
        {
          "required": [
            "modelRef"
          ]
        },
        {
          "required": [
            "model"
          ]
        }
      ],
      "additionalProperties": false
    },
    "status": {
      "description": "What an engine has computed. A reader ignores it.",
      "type": "object"
    }
  },
  "required": [
    "apiVersion",
    "kind",
    "metadata",
    "spec"
  ],
  "additionalProperties": false
};
