(** Giusti (2003), section 8.5 and Theorem 10.3. Apply the
    same weak volume equation in the orthogonal coordinates
    placing a chosen boundary point at the pole. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  EuclideanRectangularAdjoint OrthogonalMaps InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormBoundedLinearTopology CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  EllipticSystemForms SymmetricForms.
From Giusti2003 Require Import BoundaryFlatteningForms BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral BoundaryOrthogonalTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalVolumeEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Local Notation B := [set x : E | `|x| < r].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation d S f := (@current_map_differential R m k S f).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Variables (A : S_m H R^o 2) (F : X -> H) (g : X -> Y).
Local Notation A_Q := (@giusti_8_5_transformed_form R m k A Q 1).
Local Notation F_Q x := (hom_comp (F (inv x)) inv).

Theorem giusti_10_3_orthogonal_ball_volume_equation :
  (forall phi, is_elliptic_system_test B phi -> exists s : R,
    I (fun x => elliptic_form_value A (F x) (d B phi x)) s /\
    I (fun x => dotY (g x) (phi x)) s) ->
  forall theta, is_elliptic_system_test B theta -> exists s : R,
    I (fun x => elliptic_form_value A_Q (F_Q x) (d B theta x)) s /\
    I (fun x => dotY (g (inv x)) (theta x)) s.
Proof.
move=> hWeak theta hTheta.
have hInvQ := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
have hQInv := @euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ.
have hN := @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ.
have hN0 x : NX (Q x) = NX x := hN x.
have hB x : B (Q x) <-> B x.
  by change ((is_true (`|Q x : E| < r)) <-> (is_true (`|x:E| < r))); rewrite !inner_norm_topologyE hN0.
have ePre : [set x : E | B (Q x)] = B.
  apply/seteqP; split=> x; [exact: (hB x).1 | exact: (hB x).2].
have hBO x (hx : B x) : norm_domain_interior NX B x.
  have e : B = [set y : E | NX y < r].
    by apply/seteqP; split=> y; rewrite /= inner_norm_topologyE.
  rewrite e; apply: (@giusti_10_3_round_patch_interior R n r x).
  by move: hx; rewrite e.
have hV x (hx : B (Q x)) : norm_domain_interior NX [set y : E | B (Q y)] x.
  rewrite ePre; exact: hBO ((hB x).1 hx).
pose phi x := theta (Q x).
have [hPhi hdPhi] := @giusti_10_3_orthogonal_system_test R m k Q hQ B hV theta hTheta.
rewrite ePre in hPhi hdPhi.
have [s [hs hg]] := hWeak phi hPhi.
have eIm : (Q : E -> E) @` B = B.
  apply/seteqP; split=> x.
  - by move=> [y hy <-]; exact: (hB y).2 hy.
  move=> hx; exists (inv x); last exact: hQInv x.
  apply: (hB (inv x)).1; by rewrite hQInv.
have hChange f a := (@giusti_10_3_orthogonal_patch_integral R m (hom_as_linear Q) hQ B f a).
exists s; split; last first.
- pose f x := dotY (g (inv x)) (theta x).
  have e : (fun x => f (Q x)) = fun x => dotY (g x) (phi x).
    by apply: funext=> x; rewrite /f /phi hInvQ.
  have h := hChange f s%:E.
  by rewrite e eIm in h; exact: h.1 hg.
pose f x := elliptic_form_value A_Q (F_Q x) (d B theta x).
have hin x (hx : B x) : f (Q x) = elliptic_form_value A (F x) (d B phi x).
  rewrite /f giusti_8_5_transformed_formE mul1r (@hdPhi x hx).
  have eF : hom_comp (F_Q (Q x)) Q = F x.
    by apply: hom_ext=> v; rewrite !hom_compE !hInvQ.
  by rewrite eF.
have hM : I (fun x => f (Q x)) s.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ hs).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb B))=> x hx.
  by exists ((f (Q x))%:E); rewrite !real_total_integrand_graph hin.
have h := hChange f s%:E.
by rewrite eIm in h; exact: h.1 hM.
Qed.
End BoundaryOrthogonalVolumeEquation.
