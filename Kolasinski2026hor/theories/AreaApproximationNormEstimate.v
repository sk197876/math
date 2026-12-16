(** MK2, Lemma 7.6. Pass the cutoff gradient oscillation
    estimate and the mean gradient bound to the quarter ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  RealPower HolderConstant HoStatement HoScaledNormLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationNormEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Variable a : T.
Local Notation C r := [set x : T | NX (x-a) <= r].

Theorem mk2_7_6_quarter_ball_gradient_from_cutoff (r A B : R)
    (F V : X -> H) (b : H) (z : T) :
  0 < r -> 0 <= A -> NH b <= B -> C (r/2) z -> V z=0 ->
  (forall x, C (r/4) x -> V x=F x-b) ->
  (forall x y, C (r/2) x -> C (r/2) y ->
    NH (V x-V y) <= A * real_power (NX (x-y)) (1/2)) ->
  (forall x, C (r/4) x -> NH (F x) <= B+A*real_power r (1/2)) /\
  (forall x y, C (r/4) x -> C (r/4) y ->
    NH (F x-F y) <= A*real_power (NX (x-y)) (1/2)) /\
  forall (N : H -> R) (hN : is_real_norm N),
    (forall L, N L <= NH L) ->
    (@ho_scaled_norm R T (real_norm_metric_space hN) N F (C ((r/4)%R)) r (1/2)
      <= ((B+2*A*real_power r (1/2))%R)%:E)%E.
Proof.
move=> hr hA hb hz hVZ hOn hOsc.
have hPos : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have hInner x : C (r/4) x -> C (r/2) x.
  move=> hx.
  have h : r/4 <= r/2 by lra.
  exact (le_trans hx h).
have hLoc x : C (r/4) x -> NH (F x) <= B+A*real_power r (1/2).
  move=> hx.
  have hNXx : NX (x-a) <= r/4 := hx.
  have hNXz : NX (z-a) <= r/2 := hz.
  have hDist : NX (x-z) <= r.
    have e : x-z=(x-a)+(a-z) by rewrite addrA subrK.
    rewrite e; apply: le_trans (inner_norm_triangle hX _ _) _.
    rewrite -[a-z]opprB inner_normN.
    have hR : r/4+r/2 <= r by lra.
    exact (le_trans (lerD hNXx hNXz) hR).
  have hVal := hOsc x z (hInner x hx) hz.
  rewrite hVZ subr0 in hVal.
  have hMul := ler_wpM2l hA (@real_power_monotone R _ _ _ (inner_norm_nonnegative hX _) hDist hPos).
  have eF : F x=V x+b by rewrite (hOn x hx) subrK.
  rewrite eF; apply: le_trans (inner_norm_triangle hH _ _) _.
  apply: le_trans (lerD (le_trans hVal hMul) hb) _.
  by rewrite addrC.
have hDiff x y : C (r/4) x -> C (r/4) y ->
    NH (F x-F y) <= A*real_power (NX (x-y)) (1/2).
  move=> hx hy.
  have e : V x-V y=F x-F y.
    by rewrite (hOn x hx) (hOn y hy) opprB -addrA [(-b)+_]addrA addNr add0r.
  rewrite -e; exact: hOsc (hInner x hx) (hInner y hy).
split; first exact hLoc.
split; first exact hDiff.
move=> N hN hComp.
pose TN := real_norm_metric_space hN.
have hHold : (@holder_constant R T TN (C ((r/4)%R)) F (1/2) <= A%:E)%E.
  apply: holder_constant_least_finite; split; first exact hA.
  move=> x y hx hy.
  rewrite real_norm_metric_distanceE inner_metric_distanceE.
  exact: le_trans (hComp _) (hDiff x y hx hy).
have h := @ho_scaled_norm_bound R T TN N F (C (r/4)) r (1/2) _ _
  (fun x hx => le_trans (hComp _) (hLoc x hx)) hHold.
apply: le_trans h _.
rewrite lee_fin.
have e : B+A*real_power r (1/2)+real_power r (1/2)*A = B+2*A*real_power r (1/2) by ring.
by rewrite e.
Qed.
End ApproximationNormEstimate.
