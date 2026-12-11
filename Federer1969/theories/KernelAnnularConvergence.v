(** Federer (1969), 5.2.8(2), p. 543. The annular integrals of a
    locally integrable kernel converge uniformly to the integral
    over the whole ball when the input has a common norm bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import TensorUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric MetricClosedBalls
  EuclideanLebesgueDimensions LocallyIntegrableVectorFieldUP
  EssentialKernelConvolutionUP EssentialKernelConvolutionComparison
  EssentialKernelSmallBallIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelAnnularConvergence.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V).
Variables (rho M : R) (g : X -> W) (gc : R -> X -> W).

(** Source for [kernel_annular_convergence]: Federer 5.2.8(2),
    p. 543, the limit of the integrals in the annular definition
    is the integral over the entire ball. The estimate from 5.2.7
    and absolute continuity of the norm integral give uniform convergence. *)
Theorem kernel_annular_convergence :
  (0 < m)%N -> 0 < rho ->
  bilinear B -> (forall u v, NW (B u v) <= NU u * NV v) ->
  0 <= M -> (forall x, NU (f x) <= M) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f
    (fun w => if pselect (ball rho w) then K w else 0) g ->
  (forall e, 0 < e <= rho -> is_bilinear_kernel_convolution hNW B f
    (fun w => if pselect ((ball rho `\` ball e) w) then K w else 0) (gc e)) ->
  forall tolerance, 0 < tolerance ->
    exists delta, 0 < delta /\ delta <= rho /\
      forall e, 0 < e <= delta -> forall x, NW (gc e x - g x) < tolerance.
Proof.
move=> hDim hRho hB hContractive hM hBound hLocal hG hGc tolerance hTolerance.
have hM1 : 0 < M + 1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
pose p := tolerance / (M + 1).
have hp : 0 < p by rewrite /p divr_gt0.
have [d [hd hSmall]] := @essential_kernel_small_ball_norm_integral R m V NV hNV K p hDim hp hLocal.
pose delta := Num.min d rho.
have hDelta : 0 < delta by rewrite /delta lt_min hd hRho.
have hDeltaD : delta <= d by rewrite /delta ge_min lexx.
have hDeltaRho : delta <= rho by rewrite /delta ge_min lexx orbT.
exists delta; split=> //; split=> // e /andP [he hE] x.
have hErho := le_trans hE hDeltaRho.
have [a [ha hA]] := hSmall e he (le_trans hE hDeltaD).
pose outer w := if pselect (ball rho w) then K w else 0.
pose annular w := if pselect ((ball rho `\` ball e) w) then K w else 0.
pose H w := if pselect (ball e w) then NV (K w) else 0.
have hH w : 0 <= H w.
  rewrite /H; case: (pselect (ball e w))=> hw.
  - exact: real_seminorm_nonnegative hNV.1 _.
  - exact: lexx.
have hError w : NV (outer w - annular w) <= H w.
  rewrite /outer /annular /H.
  case: (pselect (ball e w))=> hInner.
  - have hOuter : ball rho w := le_trans hInner hErho.
    case: (pselect (ball rho w))=> [hIn|hNot]; last by contradiction.
    case: (pselect ((ball rho `\` ball e) w))=> [hAnn|hNot].
    + by exfalso; exact: hAnn.2 hInner.
    + by rewrite subr0.
  - case: (pselect (ball rho w))=> hOuter.
    + case: (pselect ((ball rho `\` ball e) w))=> [hAnn|hNot].
      * by rewrite subrr (real_seminorm_zero hNV.1).
      * by exfalso; exact: hNot (conj hOuter hInner).
    + case: (pselect ((ball rho `\` ball e) w))=> [hAnn|hNot].
      * by exfalso; exact: hOuter hAnn.1.
      * by rewrite subrr (real_seminorm_zero hNV.1).
have hPair u v : NW (B u v) <= 1 * (NU u * NV v) by rewrite mul1r; exact: hContractive.
have hTruncated := hGc e (introT andP (conj he hErho)).
have hEstimate := @kernel_convolution_comparison R m U V W NU NV NW hNU hNV hNW
  B f outer annular g (gc e) x M 1 a H hB ler01 hPair hM hBound
  hG hTruncated hH (fun w _ => hError w) ha.
rewrite mul1r (real_seminorm_subtract hNW.1 (g x) (gc e x)) in hEstimate.
have hBudget : p * (M + 1) = tolerance by rewrite /p divfK ?gt_eqF.
apply: le_lt_trans (le_trans hEstimate (ler_wpM2l hM (ltW hA))) _.
by rewrite -hBudget mulrDr mulr1 [M * p]mulrC ltrDl.
Qed.
End KernelAnnularConvergence.
