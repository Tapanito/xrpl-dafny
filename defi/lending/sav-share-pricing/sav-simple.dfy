datatype SingleAssetVault = SingleAssetVault(
  assetsTotal: real,
  assetsAvailable: real,
  sharesTotal: nat,
  lossUnrealized: real,
  unrealizedInterest: real,
  scalingFactor: nat
)

predicate ValidVault(v: SingleAssetVault)
{
  // The scaling factor must be between 0 and 18
  0 <= v.scalingFactor <= 18 &&
  // If sharesTotal == 0, then all other values must be zero
  if v.sharesTotal == 0 then 0.0 == v.assetsAvailable == v.assetsTotal == v.lossUnrealized == v.unrealizedInterest
  // If there are no assets in the vault, the assets available, unrealized interest, and shares must be zero, but there might be shares
  else if v.assetsTotal == 0.0 then
    0.0 == v.assetsAvailable == v.lossUnrealized == v.unrealizedInterest as real
  else
    v.assetsTotal > 0.0 && v.sharesTotal > 0 &&
    // Assets available cannot exceed total assets
    0.0 <= v.assetsAvailable <= v.assetsTotal &&
    // Unrealized loss cannot exceed total assets
    // 0.0 <= v.lossUnrealized <= v.assetsTotal &&
    // Unrealized interest cannot be negative and cannot exceed total assets
    // There is an implicit variable called principalUnrealized = assetsTotal - assetsAvailable - unrealizedInterest
    // In other words assetsTotal - unrealizedInterest = assetsAvailable + principalUnrealized
    // We do not explicitly track principalUnrealized
    0.0 <= v.unrealizedInterest < v.assetsTotal
}

function vaultValue(v: SingleAssetVault): (ret: real)
  requires ValidVault(v)
  ensures v.assetsTotal > 0.0 ==> ret > 0.0
  ensures v.assetsTotal == 0.0 ==> ret == 0.0
{
  v.assetsTotal - v.unrealizedInterest
}

method create_loan(v: SingleAssetVault, principal: real, interest: real)
  returns (v': SingleAssetVault)
  requires ValidVault(v)
  requires v.assetsAvailable >= principal
  requires 0.0 < principal <= v.assetsAvailable
  requires interest >= 0.0
  ensures ValidVault(v')
  ensures v'.assetsTotal == v.assetsTotal + interest
  ensures v'.assetsAvailable == v.assetsAvailable - principal
  ensures v'.sharesTotal == v.sharesTotal
  ensures v'.lossUnrealized == v.lossUnrealized
  ensures v'.unrealizedInterest == v.unrealizedInterest + interest
  ensures v'.scalingFactor == v.scalingFactor
{
  assert v.unrealizedInterest < v.assetsTotal;

  v' := SingleAssetVault(
    assetsTotal := v.assetsTotal + interest,
    assetsAvailable := v.assetsAvailable - principal,
    sharesTotal := v.sharesTotal,
    lossUnrealized := v.lossUnrealized,
    unrealizedInterest := v.unrealizedInterest + interest,
    scalingFactor := v.scalingFactor
  );

  assert v'.unrealizedInterest < v'.assetsTotal;
}

method repay_loan(v: SingleAssetVault, principal: real, interest: real)
  returns (v': SingleAssetVault)
  requires ValidVault(v)
  requires 0.0 < principal <= (v.assetsTotal - v.unrealizedInterest - v.assetsAvailable)
  requires 0.0 < interest <= v.unrealizedInterest
  ensures ValidVault(v')
  ensures v'.assetsTotal == v.assetsTotal
  ensures v'.assetsAvailable == v.assetsAvailable + principal + interest
  ensures v'.sharesTotal == v.sharesTotal
  ensures v'.lossUnrealized == v.lossUnrealized
  ensures v'.unrealizedInterest == v.unrealizedInterest - interest
  ensures v'.scalingFactor == v.scalingFactor
{
  assert v.assetsTotal > 0.0 && v.sharesTotal > 0 ==> ValidVault(v);
  assert v.assetsTotal == 0.0 ==> v.unrealizedInterest == 0.0;
  assert v.assetsTotal > 0.0 ==>  v.unrealizedInterest < v.assetsTotal;

  v' := SingleAssetVault(
    assetsTotal := v.assetsTotal,
    assetsAvailable := v.assetsAvailable + principal + interest,
    sharesTotal := v.sharesTotal,
    lossUnrealized := v.lossUnrealized,
    unrealizedInterest := v.unrealizedInterest - interest,
    scalingFactor := v.scalingFactor
  );

  assert v'.assetsTotal > 0.0;
  assert v'.unrealizedInterest < v'.assetsTotal;
}

method default_loan(v: SingleAssetVault, principal: real, interest: real)
  returns (v': SingleAssetVault)
  requires ValidVault(v)
  requires principal > 0.0
  requires interest > 0.0
  requires principal + interest <= v.assetsTotal
  requires principal <= (v.assetsTotal - v.unrealizedInterest - v.assetsAvailable)
  requires interest <= v.unrealizedInterest
  ensures ValidVault(v')
  ensures v'.assetsTotal >= v'.assetsAvailable
  ensures v'.assetsTotal == v.assetsTotal - principal - interest
  ensures v'.assetsAvailable == v.assetsAvailable
  ensures v'.sharesTotal == v.sharesTotal
  ensures v'.lossUnrealized == v.lossUnrealized
  ensures v'.unrealizedInterest == v.unrealizedInterest - interest
  ensures v'.scalingFactor == v.scalingFactor
{
  if (v.assetsTotal == 0.0) {
    // No-op case
    v' := v;
    return;
  }

  v' := SingleAssetVault(
    assetsTotal := v.assetsTotal - principal - interest,
    assetsAvailable := v.assetsAvailable,
    sharesTotal := v.sharesTotal,
    lossUnrealized := v.lossUnrealized,
    unrealizedInterest := v.unrealizedInterest - interest,
    scalingFactor := v.scalingFactor
  );

  if (v'.assetsTotal == 0.0) {
    assert principal + interest == v.assetsTotal;
    assert v'.unrealizedInterest == v'.assetsTotal == 0.0;
  } else {
    assert v'.unrealizedInterest < v'.assetsTotal;
  }
}

// method deposit(v: SingleAssetVault, amount: real)
//   returns (v': SingleAssetVault, sharesIssued: nat, amount': real)
//   requires ValidVault(v)
//   requires amount >= 0.0
//   ensures ValidVault(v')
//   ensures v'.sharesTotal == v.sharesTotal + sharesIssued
//   ensures v'.assetsTotal == v.assetsTotal + amount'
//   ensures v'.assetsAvailable == v.assetsAvailable + amount'
//   ensures v'.lossUnrealized == v.lossUnrealized
//   ensures v'.unrealizedInterest == v.unrealizedInterest
//   ensures sharesIssued as real <= amount' * realExp(1.0, v.scalingFactor as int)
//   ensures 0.0 <= amount' <= amount
// {


//   var sf := v.scalingFactor as int;

//   if (v.assetsTotal == 0.0) {
//     // Empty vault case
//     assert v.sharesTotal == 0;
//     RealExpMultiply(amount, v.scalingFactor);
//     sharesIssued := realExp(amount, v.scalingFactor as int).Floor;
//     amount' := realExp(sharesIssued as real, - (v.scalingFactor as int));
//     FloorLeq(realExp(amount, v.scalingFactor as int));

//     // Prove amount' <= amount
//     assert sharesIssued as real <= realExp(amount, sf);
//     RealExpMonotonicNeg(sharesIssued as real, realExp(amount, sf), -sf);
//     assert amount' <= realExp(realExp(amount, sf), -sf);

//     // Prove sharesIssued <= amount' * realExp(1.0, sf)
//     RealExpMultiply(sharesIssued as real, -sf);
//     assert amount' == sharesIssued as real * realExp(1.0, -sf);
//     RealExpInverseOne(sf);
//     assert realExp(1.0, -sf) * realExp(1.0, sf) == 1.0;
//     assert amount' * realExp(1.0, sf) == sharesIssued as real;
//   } else {
//     // Non-empty vault case
//     assert v.assetsTotal > 0.0 && v.sharesTotal > 0;
//     assert v.unrealizedInterest < v.assetsTotal;
//     assert vaultValue(v) > 0.0;

//     sharesIssued := ((amount * v.sharesTotal as real) / vaultValue(v)).Floor;
//     amount' := (vaultValue(v) * sharesIssued as real) / v.sharesTotal as real;

//     var vValue := vaultValue(v);
//     var scaleFactor := realExp(1.0, sf);

//     assert vValue > 0.0;
//     assert vValue == vaultValue(v);
//     assert vValue * scaleFactor >= v.sharesTotal as real;

//     // Prove amount' <= amount
//     var shares_exact := (amount * v.sharesTotal as real) / vValue;
//     FloorLeq(shares_exact);
//     CancelDivision(vValue, amount * v.sharesTotal as real / vValue);

//     // sharesIssued <= shares_exact = (amount * v.sharesTotal) / vValue
//     // So: sharesIssued * vValue <= amount * v.sharesTotal
//     // Thus: vValue * sharesIssued <= amount * v.sharesTotal
//     // Therefore: (vValue * sharesIssued) / v.sharesTotal <= amount
//     assert sharesIssued as real * vValue <= shares_exact * vValue;
//     assert shares_exact * vValue == amount * v.sharesTotal as real;
//     assert sharesIssued as real * vValue <= amount * v.sharesTotal as real;
//     assert amount' * v.sharesTotal as real == vValue * sharesIssued as real;
//     assert amount' * v.sharesTotal as real <= amount * v.sharesTotal as real;
//     MultiplicationCancel(amount', amount, v.sharesTotal as real);
//     assert amount' <= amount;

//     // Prove sharesIssued <= amount' * scaleFactor
//     // From: amount' = vValue * sharesIssued / v.sharesTotal
//     // We get: amount' * v.sharesTotal = vValue * sharesIssued
//     // We know: vValue * scaleFactor >= v.sharesTotal
//     // Divide both sides by v.sharesTotal: vValue * scaleFactor / v.sharesTotal >= 1
//     // Multiply by sharesIssued: vValue * scaleFactor * sharesIssued / v.sharesTotal >= sharesIssued
//     // Substitute: amount' * scaleFactor >= sharesIssued

//     assert amount' * v.sharesTotal as real == vValue * sharesIssued as real;
//     assert vValue * scaleFactor >= v.sharesTotal as real;

//     if sharesIssued == 0 {
//       assert sharesIssued as real <= amount' * scaleFactor;
//     } else {
//       assert sharesIssued > 0;
//       assert amount' * v.sharesTotal as real == vValue * sharesIssued as real;
//       // Multiply both sides by scaleFactor
//       assert amount' * v.sharesTotal as real * scaleFactor == vValue * sharesIssued as real * scaleFactor;
//       // Rearrange: amount' * scaleFactor * v.sharesTotal = vValue * scaleFactor * sharesIssued
//       assert vValue * scaleFactor * sharesIssued as real == amount' * scaleFactor * v.sharesTotal as real;
//       // We know: vValue * scaleFactor >= v.sharesTotal
//       // So: vValue * scaleFactor * sharesIssued >= v.sharesTotal * sharesIssued
//       MultiplyInequality(vValue * scaleFactor, v.sharesTotal as real, sharesIssued as real);
//       assert vValue * scaleFactor * sharesIssued as real >= v.sharesTotal as real * sharesIssued as real;
//       // From amount' * scaleFactor * v.sharesTotal = vValue * scaleFactor * sharesIssued
//       // And vValue * scaleFactor * sharesIssued >= v.sharesTotal * sharesIssued
//       // We get: amount' * scaleFactor * v.sharesTotal >= v.sharesTotal * sharesIssued
//       assert amount' * scaleFactor * v.sharesTotal as real >= v.sharesTotal as real * sharesIssued as real;
//       MultiplicationCancel(sharesIssued as real, amount' * scaleFactor, v.sharesTotal as real);
//       assert sharesIssued as real <= amount' * scaleFactor;
//     }

//   }

//   // At this point, both branches have proven: sharesIssued <= amount' * scaleFactor
//   assert sharesIssued as real <= amount' * realExp(1.0, sf);

//   v' := SingleAssetVault(
//     assetsTotal := v.assetsTotal + amount',
//     assetsAvailable := v.assetsAvailable + amount',
//     sharesTotal := v.sharesTotal + sharesIssued,
//     lossUnrealized := v.lossUnrealized,
//     unrealizedInterest := v.unrealizedInterest,
//     scalingFactor := v.scalingFactor
//   );

//   // Prove ValidVault(v')
//   var scaleFactor := realExp(1.0, sf);

//   if v.assetsTotal == 0.0 {
//     // Empty vault case - already proven in the if branch above
//     assert v'.sharesTotal == sharesIssued;
//     assert v'.assetsTotal == amount';
//     assert v'.unrealizedInterest == 0.0;

//     if sharesIssued == 0 {
//       assert v'.sharesTotal == 0;
//     } else {
//       RealExpMultiply(sharesIssued as real, -sf);
//       assert amount' == sharesIssued as real * realExp(1.0, -sf);
//       RealExpInverseOne(sf);
//       assert amount' * realExp(1.0, sf) == sharesIssued as real;
//       assert v'.assetsTotal * realExp(1.0, sf) == sharesIssued as real;
//       assert v'.assetsTotal * realExp(1.0, sf) >= v'.sharesTotal as real;
//     }
//   } else {
//     // Non-empty vault case
//     assert v'.assetsTotal > 0.0;
//     assert v'.sharesTotal > 0;
//     assert v'.unrealizedInterest == v.unrealizedInterest;

//     // Need to prove: (v'.assetsTotal - v'.unrealizedInterest) * scaleFactor >= v'.sharesTotal
//     // Which is: (v.assetsTotal + amount' - v.unrealizedInterest) * scaleFactor >= v.sharesTotal + sharesIssued
//     // Simplify: (vaultValue(v) + amount') * scaleFactor >= v.sharesTotal + sharesIssued

//     var vValue := vaultValue(v);
//     assert vValue == v.assetsTotal - v.unrealizedInterest;
//     assert v'.assetsTotal - v'.unrealizedInterest == vValue + amount';

//     // From the proof above, we showed: sharesIssued <= amount' * scaleFactor
//     assert sharesIssued as real <= amount' * scaleFactor;

//     // From ValidVault(v): vValue * scaleFactor >= v.sharesTotal
//     assert vValue * scaleFactor >= v.sharesTotal as real;

//     // Add the inequalities:
//     // vValue * scaleFactor + amount' * scaleFactor >= v.sharesTotal + sharesIssued
//     calc {
//       (v'.assetsTotal - v'.unrealizedInterest) * scaleFactor;
//     ==
//       (vValue + amount') * scaleFactor;
//     ==
//       vValue * scaleFactor + amount' * scaleFactor;
//     >=
//       v.sharesTotal as real + sharesIssued as real;
//     ==
//       v'.sharesTotal as real;
//     }
//   }
// }

// method redeem(v: SingleAssetVault, shares: nat) returns (v': SingleAssetVault, amount: real, shares': nat)
//   requires ValidVault(v)
//   requires v.sharesTotal > 0
//   requires shares <= v.sharesTotal
//   // ensures ValidVault(v')
//   ensures amount <= v.assetsAvailable
//   ensures v'.sharesTotal == v.sharesTotal - shares'
//   ensures v'.assetsTotal == v.assetsTotal - amount
//   ensures v'.assetsAvailable == v.assetsAvailable - amount
//   ensures v'.lossUnrealized == v.lossUnrealized
//   ensures v'.unrealizedInterest == v.unrealizedInterest
//   ensures v'.scalingFactor == v.scalingFactor
//   ensures shares' as real <= amount * realExp(1.0, v.scalingFactor as int)
// {

//   var sf := v.scalingFactor as int;
//   var scaleFactor := realExp(1.0, sf);

//   if (shares == 0 || v.sharesTotal == 0 || v.assetsAvailable == 0.0) {
//     // No-op case
//     v' := v;
//     amount := 0.0;
//     shares' := 0;
//     // No proofs are needed - all postconditions hold trivially
//     return;
//   }

//   amount := (vaultValue(v) * shares as real) / (v.sharesTotal as real);
//   if (amount > v.assetsAvailable || amount <= 0.0) {
//     // Insufficient liquidity - return nothing
//     v' := v;
//     amount := 0.0;
//     shares' := 0;
//     // No proofs are needed - all postconditions hold trivially
//     return;
//   }
//   shares' := shares;
//   assert shares' > 0;
//   assert amount > 0.0;

//   assert shares == shares';

//   v' := SingleAssetVault(
//     assetsTotal := v.assetsTotal - amount,
//     assetsAvailable := v.assetsAvailable - amount,
//     sharesTotal := v.sharesTotal - shares',
//     lossUnrealized := v.lossUnrealized,
//     unrealizedInterest := v.unrealizedInterest,
//     scalingFactor := v.scalingFactor
//   );
// }


function realExp(r: real, e: int): (res: real)
  decreases if e > 0 then e else -e
  ensures r == 0.0 ==> res == 0.0
  ensures r > 0.0 ==> res > 0.0
  ensures e < 0 && r >= 0.0 ==> res <= r
  ensures e > 0 && r >= 1.0 ==> res >= r
{
  if e == 0 then r
  else if e < 0 then realExp(r/10.0, e+1)
  else realExp(r*10.0, e-1)
}

lemma RealExpMultiply(a: real, e: int)
  requires a >= 0.0
  ensures realExp(a, e as int) == a * realExp(1.0, e as int)
  decreases if e > 0 then e else -e
{
  if e == 0 {
    assert realExp(a, 0) == a == a * 1.0 == a * realExp(1.0, 0);
  } else if e > 0 {
    // By induction on a * 10.0
    RealExpMultiply(a * 10.0, e - 1);
    assert realExp(a * 10.0, e-1) == (a * 10.0) * realExp(1.0, e-1);
    // Also by induction on 10.0
    RealExpMultiply(10.0, e - 1);
    assert realExp(10.0, e-1) == 10.0 * realExp(1.0, e-1);
  } else {
    RealExpMultiply(a / 10.0, e + 1);
    RealExpMultiply(0.1, e + 1);
  }
}

lemma FloorLeq(a: real)
  ensures a.Floor as real <= a
  ensures 0.0 <= a - a.Floor as real < 1.0
{}

lemma DivisionInequality(a: real, b: real, c: real)
  requires c > 0.0
  requires a <= b * c
  ensures a / c <= b
{}

lemma MultiplyInequality(a: real, b: real, c: real)
  requires a >= b
  requires c >= 0.0
  ensures a * c >= b * c
{}

lemma CancelDivision(a: real, b: real)
  requires a > 0.0
  ensures a * b / a == b
{}

lemma RealExpInverseOne(e: int)
  ensures realExp(1.0, e) * realExp(1.0, -e) == 1.0
  decreases if e >= 0 then 2 * e else 2 * (-e) + 1
{
  if e == 0 {
    // realExp(1.0, 0) * realExp(1.0, 0) = 1.0 * 1.0 = 1.0
  } else if e > 0 {
    RealExpInverseOne(e - 1);
    RealExpMultiply(10.0, e - 1);
    RealExpMultiply(0.1, -e + 1);
    calc {
      realExp(1.0, e) * realExp(1.0, -e);
    == { assert realExp(1.0, e) == realExp(10.0, e - 1); }
      realExp(10.0, e - 1) * realExp(1.0, -e);
    == { assert realExp(10.0, e - 1) == 10.0 * realExp(1.0, e - 1); }
      10.0 * realExp(1.0, e - 1) * realExp(1.0, -e);
    == { assert realExp(1.0, -e) == realExp(0.1, -e + 1); }
      10.0 * realExp(1.0, e - 1) * realExp(0.1, -e + 1);
    == { assert realExp(0.1, -e + 1) == 0.1 * realExp(1.0, -e + 1); }
      10.0 * realExp(1.0, e - 1) * 0.1 * realExp(1.0, -e + 1);
    ==
      realExp(1.0, e - 1) * realExp(1.0, -(e - 1));
    ==
      1.0;
    }
  } else {
    RealExpInverseOne(-e);
  }
}

lemma RealExpCompositionInverse(a: real, e: int)
  requires a >= 0.0
  ensures realExp(realExp(a, e), -e) == a
  decreases if e > 0 then e else -e
{
  if e == 0 {
    // realExp(realExp(a, 0), 0) = realExp(a, 0) = a
  } else if e > 0 {
    RealExpCompositionInverse(a * 10.0, e - 1);
    var inner := realExp(a, e);
    assert inner == realExp(a * 10.0, e - 1);
    var temp := realExp(inner, -e);
    assert temp == realExp(inner / 10.0, -e + 1);
    assert temp == realExp(realExp(a * 10.0, e - 1) / 10.0, -e + 1);
    assert realExp(realExp(a * 10.0, e - 1), -e + 1) == a * 10.0;
    calc {
      realExp(realExp(a, e), -e);
    ==
      realExp(realExp(a * 10.0, e - 1), -e);
    ==
      realExp(realExp(a * 10.0, e - 1) / 10.0, -e + 1);
    ==
      { var x := realExp(a * 10.0, e - 1) / 10.0;
        var y := realExp(a * 10.0, e - 1);
        assert y >= 0.0;
        assert x >= 0.0;
        RealExpMultiply(x, -e + 1);
        RealExpMultiply(y, -e + 1);
        assert realExp(x, -e + 1) == x * realExp(1.0, -e + 1);
        assert realExp(y, -e + 1) == y * realExp(1.0, -e + 1);
        assert x == y / 10.0;
        assert realExp(x, -e + 1) == realExp(y, -e + 1) / 10.0;
      }
      realExp(realExp(a * 10.0, e - 1), -e + 1) / 10.0;
    ==
      (a * 10.0) / 10.0;
    ==
      a;
    }
  } else {
    RealExpCompositionInverse(a / 10.0, e + 1);
    var inner := realExp(a, e);
    assert inner == realExp(a / 10.0, e + 1);
    assert realExp(realExp(a / 10.0, e + 1), -e - 1) == a / 10.0;
    calc {
      realExp(realExp(a, e), -e);
    ==
      realExp(realExp(a / 10.0, e + 1), -e);
    ==
      realExp(realExp(a / 10.0, e + 1) * 10.0, -e - 1);
    ==
      { var x := realExp(a / 10.0, e + 1) * 10.0;
        var y := realExp(a / 10.0, e + 1);
        RealExpMultiply(x, -e - 1);
        RealExpMultiply(y, -e - 1);
        assert realExp(x, -e - 1) == x * realExp(1.0, -e - 1);
        assert realExp(y, -e - 1) == y * realExp(1.0, -e - 1);
        assert x == y * 10.0;
        assert realExp(x, -e - 1) == realExp(y, -e - 1) * 10.0;
      }
      realExp(realExp(a / 10.0, e + 1), -e - 1) * 10.0;
    ==
      (a / 10.0) * 10.0;
    ==
      a;
    }
  }
}

lemma RealExpMonotonicNeg(a: real, b: real, e: int)
  requires a >= 0.0
  requires b >= 0.0
  requires a <= b
  requires e <= 0
  ensures realExp(a, e) <= realExp(b, e)
  decreases -e
{
  if e == 0 {
    // realExp(a, 0) = a <= b = realExp(b, 0)
  } else {
    // e < 0
    RealExpMonotonicNeg(a / 10.0, b / 10.0, e + 1);
    calc {
      realExp(a, e);
    ==
      realExp(a / 10.0, e + 1);
    <= { assert a / 10.0 <= b / 10.0; }
      realExp(b / 10.0, e + 1);
    ==
      realExp(b, e);
    }
  }
}

lemma DivisionPositive(a: real, b: real, c: real)
  requires a > 0.0
  requires b > 0.0
  requires c > 0.0
  ensures (a * b) / c == a * (b / c)
{}

lemma MultiplicationCancel(a: real, b: real, c: real)
  requires c > 0.0
  requires a * c <= b * c
  ensures a <= b
{}


lemma ZeroMultiplication(a: real)
  ensures 0.0 * a == 0.0
{}