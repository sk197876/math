(** Federer (1969), 4.3.16, p. 457. The compact image comparison
    uses uniform bounds on a ball containing the support of the
    fixed compact representative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentSupportGeometry SmoothCompactSet LipschitzUP LipschitzBasic
  FlatCurrentsUP FlatCurrentFinite IntegralCurrentClassesUP IntegralCurrentInclusions
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzSupportAgreement
  CurrentTangentClosedBallExtension CurrentTangentIntegralFlatHomotopyNear
  LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentCompactImageConvergence.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation Flat := (@is_flat_current R h2 n d (Full n) (hFull n)).
Local Notation IFlatK K := (@is_integral_flat_current_supported_in R h2 n (Full n) (hFull n) d K).
Local Notation Near := (@local_flat_current_near R h2 p d (Full p) (hFull p)).
Local Notation Range := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Lip f := (@is_locally_metric_lipschitz R (T n) (T p) (Full n) f).
Local Notation Ball M := [set x : T n | N n x <= M].
Local Notation Img f hf Q hQ := (@CurrentFlatLipschitzPushforward.value R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ).

(** Source for [current_tangent_compact_image_uniform_near]: the
    convergence of the images of one compact representative of C
    in Federer 4.3.16, p. 457. Extend over a closed ball, and use
    the support locality of 4.1.15, pp. 371–372. *)
Theorem current_tangent_compact_image_uniform_near
    (K : smooth_compact_set (hN n) (Full n)) (Q : C n) (hQ : IFlatK K Q) (hQF : Flat Q)
    (M L delta : R) :
  0 <= M -> smooth_compact_carrier K `<=` Ball M -> 1 <= L -> 0 < delta ->
  exists e : R, 0 < e /\ forall (f g : X n -> X p) (hf : Lip f) (hg : Lip g),
    @is_metric_lipschitz_bound R (T n) (T p) (Ball M) f L ->
    @is_metric_lipschitz_bound R (T n) (T p) (Ball M) g L ->
    (forall x, Ball M x -> N p (g x-f x) <= e) ->
    forall W, Near W delta (Img g hg Q hQF-Img f hf Q hQF).
Proof.
move=> hM hKM hL hDelta.
have [e [he hNear]] := @current_tangent_integral_flat_homotopy_near R h2 n p d
  K Q hQ hQF L delta hL hDelta.
have [retract [hBall [hFixed hExtend]]] := @current_tangent_closed_ball_extension R n p M hM.
have hSupp := @flat_current_supported_support R h2 n d (Full n) (hFull n) K Q
  (@integral_flat_current_is_flat_supported R h2 n (Full n) (hFull n) K d Q hQ).
exists e; split=> // f g hf hg hF hG hDisp W.
pose f' x := f (retract x).
pose g' x := g (retract x).
pose hF' := hExtend f L hF.
pose hG' := hExtend g L hG.
pose hf' := metric_lipschitz_is_local (metric_lipschitz_of_bound hF').
pose hg' := metric_lipschitz_is_local (metric_lipschitz_of_bound hG').
have hEqF x : @current_support R h2 n (Full n) (hFull n) d Q x -> f x=f' x.
  by move=> hx; rewrite /f' (hFixed x (hKM _ (hSupp _ hx))).
have hEqG x : @current_support R h2 n (Full n) (hFull n) d Q x -> g x=g' x.
  by move=> hx; rewrite /g' (hFixed x (hKM _ (hSupp _ hx))).
rewrite (@current_flat_lipschitz_support_agreement R h2 n p d (Full n) (Full p)
  (hFull n) (hFull p) g g' Range Range hg hg' Q hQF hEqG).
rewrite (@current_flat_lipschitz_support_agreement R h2 n p d (Full n) (Full p)
  (hFull n) (hFull p) f f' Range Range hf hf' Q hQF hEqF).
exact: (@hNear f' g' hf' hg' hF' hG' (fun x _ => @hDisp (retract x) (hBall x)) W).
Qed.
End CurrentTangentCompactImageConvergence.
