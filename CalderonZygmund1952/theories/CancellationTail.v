(** Calderón–Zygmund (1952), Chapter I. Integration of the
    cancellation estimate by concentric balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From CalderonZygmund1952 Require Import CellIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CancellationTail.
Variables (R : realType) (m : nat) (X : metricType R).
Variables (vol : set X -> \bar R) (D : R).
Hypotheses (mv : is_measure vol) (dp : 0 < D)
  (meas : forall a s, measure_measurable vol (metric_closed_ball a s))
  (volume : forall a s, 0 < s -> vol (metric_closed_ball a s) = (D*s^+m)%:E).
Variables (a : X) (r : R).
Hypothesis rp : 0 < r.
Local Notation B := (@metric_closed_ball R X).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation C := (D*2^+m).

(** Source for [cz_tail_layer]: blueprint lem:cancel, after
    eq:cancel:pointwise. Integrate the constant bound on a
    ball extending from radius s to radius 2s. *)
Lemma cz_tail_layer (s : R) :
  0 < s ->
  exists F : X -> R, [ /\ int F (C*r/s), forall x, 0 <= F x &
    forall x, s < mdist a x <= 2*s -> r <= F x*(r+mdist a x)^+m.+1 ].
Proof.
move=> sp.
pose c := r/s^+m.+1.
exists (fun x => c*chi (B a (2*s)) x).
have cn : 0 <= c := ltW (divr_gt0 rp (exprn_gt0 _ sp)).
split.
- have eq : c*(D*(2*s)^+m) = C*r/s.
    rewrite /c exprMn exprS.
    field; by rewrite (gt_eqF sp) (gt_eqF (exprn_gt0 m sp)).
  rewrite -eq; exact (cz_constant_integral mv c (meas _ _) (volume a (mulr_gt0 (ltr0n R 2) sp))).
- move=> x; case: (pselect (B a (2*s) x))=> hx.
  + by rewrite (characteristic_on_set (laws _) hx) mulr1.
  by rewrite (characteristic_off_set (laws _) hx) mulr0.
move=> x /andP[lo hi].
have bx : B a (2*s) x := hi.
rewrite (characteristic_on_set (laws _) bx) mulr1.
have low : s <= r+mdist a x by apply: (le_trans (ltW lo)); rewrite lerDr ltW.
have cmp := ler_wpM2l cn (lerXn2r m.+1 (ltW sp) (le_trans (ltW sp) low) low).
by rewrite /c divfK ?(gt_eqF (exprn_gt0 _ sp)) in cmp.
Qed.

(** Source for [cz_tail_finite]: blueprint lem:cancel, integral
    following eq:cancel:pointwise. Include the innermost ball
    since cancellation is also used at the smoothing scale.
    The unused geometric tail makes the bound independent of j. *)
Lemma cz_tail_finite j :
  let s := 2^+j*r in
  exists (F : X -> R) b,
    [ /\ int F b, forall x, 0 <= F x,
         forall x, mdist a x <= s -> r <= F x*(r+mdist a x)^+m.+1 &
         b + 2*C*r/s = D + 2*C ].
Proof.
elim: j=> [|j ih].
- rewrite expr0 mul1r /=.
  exists (fun x => (r^+m)^-1*chi (B a r) x), D; split.
  + have fi := cz_constant_integral mv (r^+m)^-1 (meas _ _) (volume a rp).
    by rewrite mulrCA mulVf ?mulr1 ?(gt_eqF (exprn_gt0 m rp)) in fi.
  + move=> x; case: (pselect (B a r x))=> bx.
    * rewrite (characteristic_on_set (laws _) bx) mulr1.
      by rewrite invr_ge0 exprn_ge0 ?ltW.
    by rewrite (characteristic_off_set (laws _) bx) mulr0.
  + move=> x hx; have bx : B a r x := hx.
    rewrite (characteristic_on_set (laws _) bx) mulr1.
    have lo : r <= r+mdist a x by rewrite lerDl mdist_ge0.
    have nn := ltW (exprn_gt0 m rp).
    have inv : 0 <= (r^+m)^-1 by rewrite invr_ge0.
    have cmp := ler_wpM2l inv (lerXn2r m.+1 (ltW rp) (le_trans (ltW rp) lo) lo).
    by rewrite exprS mulrCA mulVf ?mulr1 ?(gt_eqF (exprn_gt0 m rp)) in cmp.
  by rewrite mulfK ?(gt_eqF rp).
pose s := 2^+j*r.
have sp : 0 < s := mulr_gt0 (exprn_gt0 _ (ltr0n R 2)) rp.
have [F [b [fi fn near eq]]] := ih.
have [G [gi gn far]] := cz_tail_layer sp.
rewrite exprS -mulrA /=.
exists (fun x => F x + G x), (b+C*r/s); split.
- exact (real_total_integral_add mv fi gi).
- by move=> x; exact (addr_ge0 (fn x) (gn x)).
- move=> x hx; have nn := exprn_ge0 m.+1 (addr_ge0 (ltW rp) (mdist_ge0 a x)).
  case: (leP (mdist a x) s)=> h.
  + apply: (le_trans (near x h)); apply: (ler_wpM2r nn).
    by rewrite lerDl gn.
  have hfar : s < mdist a x <= 2*s by apply/andP; split.
  apply: (le_trans (far x hfar)); apply: (ler_wpM2r nn).
  by rewrite lerDr fn.
rewrite -eq -addrA; congr (_ + _).
change (C*r/s + 2*C*r/(2*s) = 2*C*r/s).
field; by rewrite (gt_eqF sp) ?pnatr_eq0.
Qed.
(** Source for [cz_tail_majorant]: blueprint lem:cancel,
    last display. A bounded observation set suffices for
    OpenAI Lemma 2.4. The integral bound is uniform both in
    the observation radius L and in the cell radius r. *)
Theorem cz_tail_majorant (L : R) :
  exists (F : X -> R) b,
    [ /\ int F b, forall x, 0 <= F x,
         forall x, mdist a x <= L -> r <= F x*(r+mdist a x)^+m.+1 &
         b <= D + 2*C ].
Proof.
have [j large] := @geometric_powers_unbounded R 2 (L/r) (ltr1n R 2).
have bound : L <= 2^+j*r by rewrite -ler_pdivrMr // ltW.
have [F [b [fi nn dom eq]]] := cz_tail_finite j.
exists F, b; split=> //.
- by move=> x hx; exact (dom x (le_trans hx bound)).
rewrite -eq lerDl.
by rewrite divr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n ?ltW.
Qed.
End CancellationTail.
