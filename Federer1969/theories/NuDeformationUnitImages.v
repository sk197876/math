(** Federer (1969), 4.2.26, p. 431. All ordinary images of
    the integral approximants can be taken in one compact
    target index, with the original support estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableCurrentBasic
  AdmissibleDeformationUP AdmissibleDeformationRectifiableIndex
  CubicalRetraction CubicalRetractionSymmetry EuclideanClosedSupportTube
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremDecomposition
  DeformationTheoremSupport DeformationTheoremClasses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitImages.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables p i : nat.
Hypothesis hp : (p <= n)%N.
Hypothesis hpi : (p <= i)%N.
Hypothesis hi : (i <= n)%N.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation push := (@deformation_push R h2 n p i a p).
Local Notation step := (@deformation_step R h2 n p i a p).
Local Notation chain := (@deformation_chain R h2 n p a p).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Local Notation g l := (@deformation_map R n l a).
Variable T : C p.
Hypothesis hT : @is_admissible_current R h2 n
  (@deformation_weight R n p a) p T.

(** Source for [nu_deformation_unit_images_support]:
    support displacement in 4.2.9(4), p. 406, applied to
    the three operators of the modular deformation on p. 431. *)
Lemma nu_deformation_unit_images_support :
  compact [set x : XT | spt p T x] ->
  [ /\ spt p (push T) `<=` tube (spt p T),
    spt p.+1 (step T) `<=` tube (spt p T) &
    spt p.+1 (chain T) `<=` tube (spt p T) ].
Proof.
move=> hC; have hTube := @deformation_tube_compact R n
  (spt p T) (2 * n%:R) hC.
split.
- apply: (@deformation_push_support R h2 n hn p i a p T _
    hp hpi (leqW hi) hT hTube).
  move=> x hx hu; apply: (@deformation_tube_member R n (spt p T)
    x (g i x) hn hx).
  exact: (@deformation_map_displacement R n p i a x hpi (leqW hi) hu ha).
- apply: (@deformation_step_support R h2 n hn p i a p T _
    hp hpi hi hT hTube).
  move=> x t hx hu ht; apply: (@deformation_tube_member R n (spt p T)
    x _ hn hx).
  exact: (@deformation_segment_displacement R n p i a x t hpi hi hu ha ht).
exact: (@deformation_chain_support_tube R h2 n hn p a p T hp ha hT hC).
Qed.

Variable K L : smooth_compact_set hNX Full.
Hypothesis hL : forall x, tube (smooth_compact_carrier K) x ->
  norm_domain_interior NX (smooth_compact_carrier L) x.
Local Notation rectIn m J :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull J).

(** Source for [nu_deformation_unit_images_rectifiable]:
    the 4.2.2 images of a rectifiable current are
    rectifiable (p. 398), and their support bounds give a
    common compact target for the limits on p. 431. *)
Lemma nu_deformation_unit_images_rectifiable :
  rectIn p K T ->
  [ /\ rectIn p L (push T), rectIn p.+1 L (step T) &
    rectIn p.+1 L (chain T) ].
Proof.
move=> hR.
have hRT : @is_rectifiable_current R h2 n Full hFull p T by exists K.
have hSpt := @rectifiable_current_support R h2 n p Full hFull K T hR.
have hc := @current_support_compact_bound R h2 n p Full hFull K T hSpt.
have [hPush hStep hChain] := nu_deformation_unit_images_support hc.
have hInside m (P : C m) : spt m P `<=` tube (spt p T) ->
  forall x, spt m P x -> norm_domain_interior NX (smooth_compact_carrier L) x.
  move=> hP x hx; apply: hL.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hSpt
    (lexx _) x (hP x hx)).
split.
- apply: (@rectifiable_current_interior_index R h2 n Full hFull p L).
    exact: (@deformation_push_rectifiable R h2 n hn p i a p T
      hp hpi (leqW hi) hT hRT).
  exact: hInside hPush.
- apply: (@rectifiable_current_interior_index R h2 n Full hFull p.+1 L).
    exact: (@deformation_step_rectifiable R h2 n hn p i a p T
      hp hpi hi hT hRT).
  exact: hInside hStep.
apply: (@rectifiable_current_interior_index R h2 n Full hFull p.+1 L).
  exact: (@deformation_chain_rectifiable R h2 n hn p a p T hp hT hRT).
exact: hInside hChain.
Qed.
End NuDeformationUnitImages.
