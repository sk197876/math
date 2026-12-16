(** OpenAI (2026), Lemma 6.1. Counting the intervals without witnesses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessChain ExcessCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [witness_hit_price] and [witness_miss_price]:
    blueprint eq:pk:level-spacing. With a hit the number of
    selected intervals increases by one. Without a hit the
    decrease of the ratio pays for one more interval. *)
Local Lemma witness_hit_price (R : realType) (a b k n p g : R) :
  (k-n)* p <= b+k*g -> b <= a+g ->
  (k+1-(n+1))* p <= a+(k+1)*g.
Proof.
move=> count budget.
rewrite (_ : k+1-(n+1) = k-n); last by ring.
rewrite (_ : a+(k+1)*g = a+g+k*g); last by ring.
exact (le_trans count (lerD budget (lexx _))).
Qed.

Local Lemma witness_miss_price (R : realType) (a b c k n p g : R) :
  (k-n)* p <= c+k*g -> c+p <= b -> b <= a+g ->
  (k+1-n)* p <= a+(k+1)*g.
Proof.
move=> count step budget.
rewrite (_ : (k+1-n)* p = (k-n)* p+p); last by ring.
apply: le_trans (lerD count (lexx p)) _.
rewrite (_ : a+(k+1)*g = a+g+k*g); last by ring.
by rewrite addrAC; exact (lerD (le_trans step budget) (lexx _)).
Qed.

Section WitnessSelection.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a : line -> line) (W : R -> R) (hit : R -> Prop).
Variables (U V top r gain loss : R).
Local Notation chain := (@aer_witness_chain R a hit V r).
Hypotheses (rp : 0 < r) (high : top <= a V)
  (cont : forall t, U <= t <= V -> {for t, continuous a})
  (pos : forall t, U <= t <= V -> 0 <= W t)
  (up : forall x y, U <= x -> x <= y -> y <= V -> W y <= W x+gain)
  (down : forall x y, U <= x -> x <= y -> y <= V -> a y-a x = r ->
    (forall t, x <= t <= y -> ~ hit t) -> W y+loss <= W x).

(** Source for [aer_witness_selection]: blueprint pk:witnesses,
    eq:pk:level-spacing. Traverse every other interval of
    width r. A traversal without a witness costs at least
    [loss]. Each intervening interval contributes at most
    [gain], irrespective of its duration. *)
Theorem aer_witness_selection (k : nat) (u h : R) :
    U <= u <= V -> a u <= h -> h+k%:R*(2* r) <= top ->
    exists (n : nat) T, chain u h top n T /\
      (k%:R-n%:R)* loss <= W u+k%:R* gain.
Proof.
move: u h; elim: k=> [|k ih] u h iu lo room.
- exists 0%N,(fun _ : nat => u); split; first by split=> [i|i j] //; rewrite ltn0.
  by rewrite !mul0r subrr mul0r addr0; exact (@pos u iu).
rewrite -addn1 natrD in room *.
have rn := ltW rp.
have nonneg := mulr_ge0 (ler0n R k) (mulr_ge0 (ler0n R 2) rn).
have total : h+2* r+k%:R*(2* r) <= top by rewrite mulrDl mul1r in room; lra.
have first : h+r <= top by move: total nonneg rn; lra.
have [uu uv] := andP iu.
have continuous0 t (it : u <= t <= V) :=
  @cont t (introT andP (conj (le_trans uu (andP it).1) (andP it).2)).
have [x [y [/andP[ux xy] yv ax ay confined]]] :=
  @aer_excess_band_traversal R u V h (h+r) a uv continuous0 lo
    (ltac:(by rewrite ltrDl)) (le_trans first high).
have uy := le_trans ux (ltW xy).
have [n [T [tail count]]] := ih y (h+2* r)
  (introT andP (conj (le_trans uu uy) yv)) (ltac:(by rewrite ay; lra)) total.
case: (pselect (exists t : R, x <= t <= y /\ hit t))=> [[t [it good]]|none].
- have [xt ty] := andP it.
  exists n.+1,(fun i => if i is j.+1 then T j else t); split.
  + exact (aer_witness_prepend rp (introT andP (conj (le_trans ux xt) ty))
      yv (confined t it) first good tail).
  rewrite -(addn1 n) natrD.
  have budget := @up u y uu uy yv.
  exact (witness_hit_price count budget).
exists n,T; split.
- exact (aer_witness_later uy (ltac:(by lra) : h <= h+2* r) tail).
have step := @down x y (le_trans uu ux) (ltW xy) yv
  (ltac:(by rewrite ax ay [h+r]addrC addrK)) (fun t it good => none (ex_intro _ t (conj it good))).
have budget := @up u x uu ux (le_trans (ltW xy) yv).
exact (witness_miss_price count step budget).
Qed.
End WitnessSelection.
