/**
  * First Loss Capital (FLC) Proportional Model
  * ============================================
  * 
  * This module implements a formally verified model for a First Loss Capital system
  * where coverage is allocated proportionally across loans. The model ensures that
  * the loan broker always maintains sufficient coverage to meet minimum requirements.
  * 
  * Key Concepts:
  * - debt_total: Total outstanding debt across all loans
  * - cover_minimum: Minimum coverage ratio required (0.0 to 1.0)
  * - cover_liquidation: Percentage of allocated cover that gets liquidated on default (0.0 to 1.0)
  * - cover_available: Total first loss capital available for coverage
  * 
  * Invariant: cover_available >= debt_total * cover_minimum
  * This ensures there's always enough cover to meet the minimum coverage requirement.
  */

/**
  * LoanBroker state representing the first loss capital pool.
  * 
  * Fields:
  * - debt_total: Sum of all outstanding loan principals
  * - cover_minimum: Required minimum coverage ratio (e.g., 0.1 = 10% coverage required)
  * - cover_liquidation: Fraction of allocated cover used when a loan defaults
  * - cover_available: Total first loss capital in the pool
  */
datatype LoanBroker = LoanBroker(
  debt_total: real,
  cover_minimum: real,
  cover_available: real
)


method print_loan_broker(lb: LoanBroker)
{
  print "LoanBroker State:\n";
  print "  debt_total: ", lb.debt_total, "\n";
  print "  cover_minimum: ", lb.cover_minimum, "\n";
  print "  cover_available: ", lb.cover_available, "\n";
}
/**
  * Validity predicate ensuring the LoanBroker state is well-formed.
  * 
  * Constraints:
  * 1. debt_total >= 0: Cannot have negative debt
  * 2. 0 <= cover_minimum <= 1: Coverage ratio is a percentage
  * 3. 0 <= cover_liquidation <= 1: Liquidation ratio is a percentage
  * 4. cover_available >= debt_total * cover_minimum: Sufficient cover for all debt
  */
predicate ValidLoanBroker(lb: LoanBroker)
{
  lb.debt_total >= 0.0 &&
  lb.cover_minimum >= 0.0 &&
  lb.cover_minimum <= 1.0 &&
  lb.cover_available >= lb.debt_total * lb.cover_minimum
}

/**
  * Predicate to check if additional debt can be added while maintaining coverage.
  * 
  * Returns true iff the new total debt would still be adequately covered.
  */
predicate CanAddDebt(lb: LoanBroker, additional_debt: real)
{
  (lb.debt_total + additional_debt) * lb.cover_minimum <= lb.cover_available
}


/**
  * Returns the minimum of two real numbers.
  */
function Min(a: real, b: real): real
{
  if a <= b then a else b
}


/**
  * Add additional first loss capital to the pool.
  * 
  * This operation always succeeds and preserves validity since adding cover
  * only strengthens the coverage invariant.
  * 
  * @param lb: Current loan broker state (must be valid)
  * @param additional_cover: Amount of cover to add (must be non-negative)
  * @returns new_lb: Updated state with increased cover_available
  */
method add_cover(lb: LoanBroker, additional_cover: real) returns (new_lb: LoanBroker)
  requires ValidLoanBroker(lb)
  requires additional_cover >= 0.0
  ensures ValidLoanBroker(new_lb)
  ensures new_lb.debt_total == lb.debt_total
  ensures new_lb.cover_minimum == lb.cover_minimum
  ensures new_lb.cover_available == lb.cover_available + additional_cover
{
  new_lb := LoanBroker(
    lb.debt_total,
    lb.cover_minimum,
    lb.cover_available + additional_cover
  );
}

/**
  * Remove first loss capital from the pool.
  * * This operation is only permitted if the remaining cover is sufficient 
  * to satisfy the ValidLoanBroker invariant.
  * * @param lb: Current loan broker state (must be valid)
  * @param amount: Amount of capital to withdraw (must be non-negative)
  * @returns new_lb: Updated state with decreased cover_available
  */
method remove_cover(lb: LoanBroker, amount: real) returns (new_lb: LoanBroker)
  requires ValidLoanBroker(lb)
  requires amount >= 0.0
  // Safety Constraint: The remaining cover must be >= required minimum
  requires lb.cover_available - amount >= lb.debt_total * lb.cover_minimum
  ensures ValidLoanBroker(new_lb)
  ensures new_lb.debt_total == lb.debt_total
  ensures new_lb.cover_minimum == lb.cover_minimum
  ensures new_lb.cover_available == lb.cover_available - amount
{
  new_lb := LoanBroker(
    lb.debt_total,
    lb.cover_minimum,
    lb.cover_available - amount
  );
}

/**
  * Attempt to add debt to the pool.
  * 
  * The debt is only added if sufficient coverage exists. If adding the debt
  * would violate the coverage invariant, the operation is a no-op.
  * 
  * @param lb: Current loan broker state (must be valid)
  * @param additional_debt: Amount of debt to add (must be non-negative)
  * @returns new_lb: Updated state (debt increased only if CanAddDebt holds)
  */
method add_debt(lb: LoanBroker, additional_debt: real) returns (new_lb: LoanBroker)
  requires ValidLoanBroker(lb)
  requires additional_debt >= 0.0
  ensures ValidLoanBroker(new_lb)
  ensures if CanAddDebt(lb, additional_debt) then new_lb.debt_total == lb.debt_total + additional_debt else new_lb.debt_total == lb.debt_total
  ensures new_lb.cover_minimum == lb.cover_minimum
  ensures new_lb.cover_available == lb.cover_available
{
  if (lb.debt_total + additional_debt) * lb.cover_minimum > lb.cover_available {
    // Insufficient coverage - reject the debt addition
    new_lb := LoanBroker(
      lb.debt_total,
      lb.cover_minimum,
      lb.cover_available
    );
  } else {
    // Sufficient coverage - accept the debt
    new_lb := LoanBroker(
      lb.debt_total + additional_debt,
      lb.cover_minimum,
      lb.cover_available
    );
  }
}

/**
  * Process a loan default, removing debt and liquidating proportional cover.
  * 
  * When a loan defaults:
  * 1. The defaulted amount is removed from total debt
  * 2. A proportional share of the first loss capital is liquidated
  * 3. The liquidated amount is bounded by the loan's share of coverage
  * 
  * Key property: ValidLoanBroker is preserved after the default.
  * 
  * @param lb: Current loan broker state (must be valid)
  * @param default_amount: Principal amount that defaulted (0 <= default_amount <= debt_total)
  * @returns new_lb: Updated state with reduced debt and cover
  * @returns covered_amount: Amount of first loss capital liquidated
  */
method default_loan(lb: LoanBroker, default_amount: real) returns (new_lb: LoanBroker, covered_amount: real)
  requires ValidLoanBroker(lb)
  requires 0.0 <= default_amount <= lb.debt_total
  ensures 0.0 <= covered_amount <= default_amount
  ensures covered_amount <= Min(lb.cover_available, lb.debt_total * lb.cover_minimum)
  ensures ValidLoanBroker(new_lb)
  ensures new_lb.debt_total == lb.debt_total - default_amount
  ensures new_lb.cover_minimum == lb.cover_minimum
  ensures new_lb.cover_available == lb.cover_available - covered_amount
{
  covered_amount := calculate_default(lb, default_amount);
  var new_debt := lb.debt_total - default_amount;
  var new_cover := lb.cover_available - covered_amount;

  new_lb := LoanBroker(
    new_debt,
    lb.cover_minimum,
    new_cover
  );
}

/**
  * Calculate the amount of first loss capital to liquidate for a default.
  * 
  * Formula: covered_amount = loan_share * capped_cover * cover_liquidation
  * 
  * Where:
  * - loan_share = default_amount / debt_total (proportional share of the defaulted loan)
  * - capped_cover = Min(cover_available, debt_total * cover_minimum) (usable coverage)
  * - cover_liquidation = fraction of allocated cover actually liquidated
  * 
  * Key properties proven:
  * 1. result >= 0 (non-negative)
  * 2. result <= default_amount (cannot liquidate more than defaulted)
  * 3. result <= default_amount * cover_minimum (proportional bound)
  * 4. result <= capped_cover (cannot exceed available coverage)
  * 
  * @param lb: Current loan broker state
  * @param default_amount: Amount that defaulted
  * @returns result: Amount of cover to liquidate
  */
function calculate_default(lb: LoanBroker, default_amount: real): (result: real)
  requires ValidLoanBroker(lb)
  requires 0.0 <= default_amount <= lb.debt_total
  ensures 0.0 <= result <= default_amount
  // the result cannot exceed the the minimum required cover
  ensures result <= lb.debt_total * lb.cover_minimum
  ensures result == default_amount * lb.cover_minimum
  ensures result <= lb.cover_available
{
  if lb.debt_total == 0.0 || lb.cover_minimum == 0.0 then
    // No debt means no default possible (default_amount must be 0)
    0.0
  else
    assert lb.cover_minimum > 0.0;
    var default_covered: real := default_amount * lb.cover_minimum;

    LemmaProductBound(lb.cover_minimum, default_amount);

    default_covered
}

// ============================================================================
// Helper Lemmas for Real Number Arithmetic
// ============================================================================
// Dafny's reasoning about real numbers requires explicit lemmas for properties
// that seem obvious but need mechanical verification.

/**
  * Lemma: Product of non-negative numbers is non-negative.
  */
lemma LemmaNonNegProduct(a: real, b: real)
  requires a >= 0.0
  requires b >= 0.0
  ensures a * b >= 0.0
{}

/**
  * Lemma: Multiplying a non-negative value by a factor in [0,1] yields
  * a result no larger than the original value.
  */
lemma LemmaProductBound(factor: real, value: real)
  requires 0.0 <= factor <= 1.0
  requires value >= 0.0
  ensures factor * value <= value
{}

/**
  * Lemma: Multiplication preserves inequalities when the multiplier is non-negative.
  * If a <= b and factor >= 0, then factor * a <= factor * b.
  */
lemma LemmaMultiplyBothSides(factor: real, a: real, b: real)
  requires factor >= 0.0
  requires a <= b
  ensures factor * a <= factor * b
{}

/**
  * Lemma: Multiplication is monotonic on the right.
  * If b <= c and a >= 0, then a * b <= a * c.
  */
lemma LemmaMonotoneMultRight(a: real, b: real, c: real)
  requires a >= 0.0
  requires b <= c
  ensures a * b <= a * c
{}

/**
  * Lemma: Product of two numbers in [0,1] is at most 1.
  */
lemma LemmaProductOfFractionsLeOne(a: real, b: real)
  requires 0.0 <= a <= 1.0
  requires 0.0 <= b <= 1.0
  ensures a * b <= 1.0
{
  // Proof: a * b <= a * 1 = a <= 1
  LemmaMonotoneMultRight(a, b, 1.0);
}

/**
  * Lemma: Multiplying by 1.0 is identity.
  */
lemma LemmaMultiplyByOne(a: real)
  ensures a * 1.0 == a
{}

/**
  * Lemma: Division followed by multiplication cancels out.
  * If b > 0, then (a / b) * b == a.
  */
lemma LemmaDivMult(a: real, b: real)
  requires b > 0.0
  ensures (a / b) * b == a
{}

/**
  * Lemma: For full coverage (cover_min = 1, cover_liq = 1),
  * the covered amount equals the default amount.
  */
lemma LemmaFullCoverageExact(debt_total: real, default_amount: real, cover_available: real)
  requires debt_total > 0.0
  requires 0.0 <= default_amount <= debt_total
  requires cover_available >= debt_total  // Full coverage
  ensures (default_amount / debt_total) * debt_total * 1.0 == default_amount
{
  LemmaDivMult(default_amount, debt_total);
  LemmaMultiplyByOne(default_amount);
}

method ScenarioMultipleLoans()
{
  var lb := LoanBroker(0.0, 0.1, 0.0);
  var loans := [100.0, 200.0, 300.0, 400.0, 500.0];

  var sum := 0.0;
  for i := 0 to |loans|
    invariant ValidLoanBroker(lb)
    invariant sum == lb.debt_total
    invariant sum == SumLoans(loans, 0, i)
  {
    print "Adding cover: ", loans[i] * lb.cover_minimum, " and debt: ", loans[i], "\n";
    lb := add_cover(lb, loans[i] * lb.cover_minimum);
    var lb2 := add_debt(lb, loans[i]);
    sum := sum + loans[i];

    LemmaSumLoansExtend(loans, i);

    lb := lb2;
  }

  print "State after adding multiple loans:\n";
  print_loan_broker(lb);

  print "Defaulting loans one by one:\n";
  var i := |loans|;
  while i > 0
    invariant ValidLoanBroker(lb)
    invariant 0 <= i <= |loans|
    invariant lb.debt_total == SumLoans(loans, 0, i)
  {
    i := i - 1;  // Decrement first so i is in valid bounds for loans[i]

    // Before defaulting: debt_total == SumLoans(loans, 0, i+1)
    // We need to prove loans[i] <= debt_total
    LemmaSumLoansExtend(loans, i);
    LemmaSumLoansNonNegative(loans, 0, i);

    var covered : real;
    lb, covered := default_loan(lb, loans[i]);

    print "Defaulted loan: ", loans[i], ", Covered amount: ", covered, "\n";
    print "State after default:\n";
    print_loan_broker(lb);
  }
}

// Add this function before ScenarioMultipleLoans
function SumLoans(loans: seq<real>, start: nat, end: nat): (result: real)
  requires 0 <= start <= end <= |loans|
  ensures result == if start >= end then 0.0 else loans[start] + SumLoans(loans, start + 1, end)
  decreases end - start
{
  if start >= end then 0.0
  else loans[start] + SumLoans(loans, start + 1, end)
}

// Lemma: Each loan amount is at most the sum from that index onwards
lemma LemmaSumLoansLowerBound(loans: seq<real>, i: nat, j: nat)
  requires 0 <= i < j <= |loans|
  requires forall k :: 0 <= k < |loans| ==> loans[k] >= 0.0
  ensures loans[i] <= SumLoans(loans, i, j)
  decreases j - i
{
  // Base case: j = i + 1, then SumLoans(loans, i, i+1) = loans[i] + 0 = loans[i]
  // Inductive case: SumLoans(loans, i, j) = loans[i] + SumLoans(loans, i+1, j)
  //                Since all loans are non-negative, SumLoans(loans, i+1, j) >= 0
  //                Therefore SumLoans(loans, i, j) >= loans[i]
}

// Lemma: Subtracting the first element from SumLoans gives the tail sum
lemma LemmaSumLoansDecompose(loans: seq<real>, i: nat, j: nat)
  requires 0 <= i < j <= |loans|
  ensures SumLoans(loans, i, j) - loans[i] == SumLoans(loans, i + 1, j)
{
  // This follows directly from the definition of SumLoans
}

// Lemma: Adding one element extends the sum
lemma LemmaSumLoansExtend(loans: seq<real>, i: nat)
  requires 0 <= i < |loans|
  ensures SumLoans(loans, 0, i) + loans[i] == SumLoans(loans, 0, i + 1)
{
  // Prove by induction on i
  if i == 0 {
    // Base: SumLoans(loans, 0, 0) + loans[0] = 0 + loans[0] = loans[0]
    //       SumLoans(loans, 0, 1) = loans[0] + SumLoans(loans, 1, 1) = loans[0] + 0 = loans[0]
    assert SumLoans(loans, 0, 0) == 0.0;
    assert SumLoans(loans, 1, 1) == 0.0;
  } else {
    // Inductive: SumLoans(loans, 0, i) = loans[0] + SumLoans(loans, 1, i)
    //            SumLoans(loans, 0, i) + loans[i] = loans[0] + SumLoans(loans, 1, i) + loans[i]
    //            By IH: SumLoans(loans, 1, i) + loans[i] = SumLoans(loans, 1, i+1)
    //            So: loans[0] + SumLoans(loans, 1, i+1) = SumLoans(loans, 0, i+1)
    LemmaSumLoansExtendHelper(loans, 1, i);
  }
}

// Helper lemma for SumLoans extension starting from arbitrary index
lemma LemmaSumLoansExtendHelper(loans: seq<real>, start: nat, i: nat)
  requires 0 <= start <= i < |loans|
  ensures SumLoans(loans, start, i) + loans[i] == SumLoans(loans, start, i + 1)
  decreases i - start
{
  if start == i {
    assert SumLoans(loans, start, i) == 0.0;
  } else {
    LemmaSumLoansExtendHelper(loans, start + 1, i);
  }
}

// Lemma: Sum of non-negative numbers is non-negative
lemma LemmaSumLoansNonNegative(loans: seq<real>, start: nat, end: nat)
  requires 0 <= start <= end <= |loans|
  requires forall k :: 0 <= k < |loans| ==> loans[k] >= 0.0
  ensures SumLoans(loans, start, end) >= 0.0
  decreases end - start
{
  if start >= end {
    assert SumLoans(loans, start, end) == 0.0;
  } else {
    // SumLoans(loans, start, end) = loans[start] + SumLoans(loans, start+1, end)
    // By IH: SumLoans(loans, start+1, end) >= 0.0
    // Since loans[start] >= 0.0, their sum is >= 0.0
    LemmaSumLoansNonNegative(loans, start + 1, end);
  }
}

method ScenarioEmptyBroker()
{
  // 1. Initialization: No debt, 10% min coverage requirement, 0 available cover.
  var lb := LoanBroker(0.0, 0.0, 0.0);

  // This is valid because 0.0 >= 0.0 * 0.1
  assert ValidLoanBroker(lb);
  print "Initial State: No debt, no cover.\n";
  lb := add_debt(lb, 1000.0);

  var covered: real;
  lb,covered := default_loan(lb, 250.0);

  assert lb.debt_total == 750.0;
  assert covered == 0.0;
  assert lb.cover_available == 0.0;
  lb,covered := default_loan(lb, 250.0);

  assert lb.debt_total == 500.0;
  assert covered == 0.0;
  assert lb.cover_available == 0.0;
  lb,covered := default_loan(lb, 250.0);

  assert lb.debt_total == 250.0;
  assert covered == 0.0;
  assert lb.cover_available == 0.0;

  lb,covered := default_loan(lb, 250.0);
  assert lb.debt_total == 0.0;
  assert covered == 0.0;
  assert lb.cover_available == 0.0;
}

method ScenarioProportionalDefault()
{
  // 1. Initialization: Empty broker with 10% min cover and 50% liquidation ratio
  var lb := LoanBroker(0.0, 0.1, 0.0);
  assert ValidLoanBroker(lb);

  // 2. Add cover: Must have at least 100.0 to support 1000.0 debt at 10% min cover
  lb := add_cover(lb, 100.0);

  // 3. Add debt
  lb := add_debt(lb, 1000.0);
  assert lb.debt_total == 1000.0;
  assert lb.cover_available == 100.0;

  var covered: real;

  // 4. Default Event 1: $250 default
  // Calculation: loan_share (250/1000 = 0.25) * capped_cover (100) * liquidation (0.5) = 12.5
  var lb2, covered2 := default_loan(lb, 250.0);
  assert lb2.debt_total == 750.0;
  assert lb2.cover_available == lb.cover_available - covered2;

  // 5. Default Event 2: $250 default
  // Calculation: loan_share (250/750 = 0.333...) * capped_cover (min(87.5, 750*0.1=75)) * 0.5
  // loan_share (1/3) * 75 * 0.5 = 12.5
  var lb3, covered3 := default_loan(lb2, 250.0);
  assert lb3.debt_total == 500.0;
  assert lb3.cover_available == lb2.cover_available - covered3;

  // 6. Default Event 3: $250 default
  // Calculation: loan_share (250/500 = 0.5) * capped_cover (min(75, 500*0.1=50)) * 0.5
  // 0.5 * 50 * 0.5 = 12.5
  var lb4, covered4 := default_loan(lb3, 250.0);
  assert lb4.debt_total == 250.0;
  assert lb4.cover_available == lb3.cover_available - covered4;

  // 7. Default Event 4: $250 default
  // Calculation: loan_share (250/250 = 1.0) * capped_cover (min(62.5, 250*0.1=25)) * 0.5
  // 1.0 * 25 * 0.5 = 12.5
  var lb5, covered5 := default_loan(lb4, 250.0);
  assert lb5.debt_total == 0.0;
  assert lb5.cover_available == lb4.cover_available - covered5;

  assert ValidLoanBroker(lb5);
}


method ScenarioFullCoverDefault()
{
  // 1. Initialization: Empty broker with 100% min cover and 100% liquidation ratio
  var lb := LoanBroker(0.0, 1.0, 0.0);
  assert ValidLoanBroker(lb);

  // 2. Add cover: Must have at least 1000.0 to support 1000.0 debt at 100% min cover
  lb := add_cover(lb, 1000.0);
  // 3. Add debt
  lb := add_debt(lb, 1000.0);
  assert lb.debt_total == 1000.0;
  assert lb.cover_available == 1000.0;

  var lb2, covered2 := default_loan(lb, 500.0);
  assert lb2.debt_total == 500.0;
  assert lb2.cover_available == lb.cover_available - covered2;

  print "State after full coverage default:\n";
  print_loan_broker(lb2);

  var lb3, covered3 := default_loan(lb2, 500.0);
  assert lb3.debt_total == 0.0;
  assert lb3.cover_available == lb2.cover_available - covered3;

  print "State after full coverage default:\n";
  print_loan_broker(lb3);
}

method ScenarioTenPercent()
{
  var lb := LoanBroker(0.0, 0.1, 0.0);
  assert ValidLoanBroker(lb);

  // 2. Add cover: Must have at least 1000.0 to support 1000.0 debt at 100% min cover
  lb := add_cover(lb, 1000.0);
  // 3. Add debt
  lb := add_debt(lb, 100.0);
  assert lb.debt_total == 100.0;
  assert lb.cover_available == 1000.0;

  var lb2, covered2 := default_loan(lb, 50.0);
  assert lb2.debt_total == 50.0;
  assert lb2.cover_available == lb.cover_available - covered2;

  print "State after full coverage default:\n";
  print_loan_broker(lb2);
  print "Covered amount: ", covered2, "\n";
}


method Main()
{
  ScenarioMultipleLoans();
  return;
  ScenarioTenPercent();
  ScenarioEmptyBroker();
  ScenarioProportionalDefault();
  ScenarioFullCoverDefault();
}