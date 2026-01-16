# First Loss Capital (FLC) Proportional Model

A formally verified model in **Dafny** for a First Loss Capital system. This project provides a mathematically proven framework for managing loan debt against a shared pool of first-loss capital, ensuring that coverage requirements are never breached during debt addition, capital withdrawal, or loan defaults.

---

## 📌 Core Overview

The FLC Proportional Model manages a **Loan Broker** state. It ensures that the system is always "Valid" based on a core safety invariant. Coverage is allocated **proportionally**; when a loan defaults, it only claims its fair share of the available capital pool, protecting the remaining capital for other loans in the portfolio.

### The Security Invariant

The model's integrity is defined by the following inequality:


---

## 🛠 Model Structure

### 1. State Representation (`LoanBroker`)

The system state is a `datatype` containing:

* `debt_total`: Sum of all outstanding loan principals.
* `cover_minimum`: Required coverage ratio (e.g., `0.1` for 10%).
* `cover_liquidation`: Fraction of allocated cover actually paid out on default.
* `cover_available`: The current total capital in the FLC pool.

### 2. Key Operations

* **`add_debt`**: Increases debt only if the invariant remains true.
* **`add_cover` / `remove_cover**`: Manages the capital pool size with safety checks.
* **`default_loan`**: Reduces debt and liquidates a proportional slice of capital.

---

## 🧮 Proportional Liquidation Logic

The amount of capital liquidated during a default is calculated using a four-step proportional process:

1. **Loan Share**: 
2. **Capped Cover**: 
3. **Allocated Cover**: 
4. **Final Result**: 

---

## 🛡 Formal Verification

This project uses **Dafny's** SMT solvers to prove correctness. Because the model involves non-linear real-number arithmetic (multiplication and division), it includes several **Arithmetic Lemmas** to guide the verifier:

* **Boundary Proofs**: Ensures .
* **Monotonicity**: Proves that adding capital or reducing debt preserves the validity of the system.
* **Fractional Integrity**: Lemmas ensuring products of ratios (0.0 to 1.0) remain within the expected bounds.

---

## 🚀 Usage Examples

The model includes three distinct verified scenarios:

| Scenario | Description |
| --- | --- |
| **Empty Broker** | Demonstrates the system starting with zero capital and handling defaults with no available cover. |
| **Proportional Default** | Shows a 10% cover pool where four sequential defaults reduce capital incrementally. |
| **Full Coverage** | A "Pass-through" scenario where 100% cover and 100% liquidation result in capital paying out 1:1 for debt. |

### Running the Model

1. Install the [Dafny VS Code Extension](https://marketplace.visualstudio.com/items?itemName=dafny-lang.ide-vscode).
2. Open the `.dfy` file.
3. The Dafny Verification Engine will automatically verify all methods and lemmas in the background.


> **Note**: This model uses `real` numbers for mathematical precision. In a production implementation (e.g., Solidity or Rust), consider using fixed-point arithmetic to handle rounding.

