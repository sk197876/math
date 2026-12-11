(** Federer (1969), 4.2.26, p. 431. Each finite cut of the
    cubical deformation has compactly supported rectifiable
    images and explicit mass bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  AdmissibleDeformationUP AdmissibleDeformationRectifiableIndex
  CubicalSkeleton CubicalRetraction CubicalRetractionSymmetry
  EuclideanClosedSupportTube
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremClasses
  DeformationTheoremSupport DeformationTheoremCompact DeformationTheoremMass
  NuDeformationCompactWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCompactImages.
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
Variable K L : smooth_compact_set hNX Full.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Variable k : nat.
Hypothesis hk : (k <= n)%N.
Local Notation u := (fun x : X => @cubical_retraction_weight R n k (x + a)).
Local Notation v := (@deformation_weight R n k a).
Variable c : R.
Hypothesis hc : 0 < c.
Hypothesis hCut : forall x, smooth_compact_carrier K x -> c <= u x.
Local Notation tube :=
  (@euclidean_closed_support_tube R n (smooth_compact_carrier K) (2 * n%:R)).
Hypothesis hL : forall x, tube x ->
  norm_domain_interior NX (smooth_compact_carrier L) x.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation integral p :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation rectSource p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K).
Local Notation rectTarget p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull L).
Local Notation adm p := (@is_admissible_current R h2 n v p).
Local Notation massBase p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation push i p := (@deformation_push R h2 n k i a p).
Local Notation step i p := (@deformation_step R h2 n k i a p).
Local Notation mapAt i := (@deformation_map R n i a).

(** Source for [nu_deformation_compact_admissible]: an integral
    current on the compact cut is admissible for the cubical weight
    by 4.2.2, p. 397 and 4.2.9, p. 407. *)
Lemma nu_deformation_compact_admissible p (T : C p) :
  integral p T -> adm p T.
Proof.
move=> hI.
have hN := (integral_current_normal_supported hI).1.
have hnR : 0 < (n%:R : R) by rewrite ltr0n.
have hC : 0 < c / n%:R by rewrite divr_gt0.
apply: (@deformation_support_admissible R h2 n v p T _ hN hC).
move=> x hx.
have hR := integral_current_is_rectifiable_supported hI.
have hK := @rectifiable_current_support R h2 n p Full hFull K T hR x hx.
have hU := @hCut x hK.
have hi : 0 <= (n%:R : R)^-1 by rewrite invr_ge0 ltW.
rewrite /deformation_weight.
exact: (ler_wpM2r hi hU).
Qed.

(** Source for [nu_deformation_compact_push_bound]: compact-cut
    image under the cubical map, with the original support and
    mass bounds of 4.2.9, p. 407, for the extension on p. 431. *)
Lemma nu_deformation_compact_push_bound i p (T : C p) :
  (k <= i)%N -> (i <= n.+1)%N -> integral p T ->
  rectTarget p (push i p T) /\
  (massBase p (push i p T) <=
    (n%:R ^+ p * c^-1 ^+ p)%:E * massBase p T)%E.
Proof.
move=> hki hi hI.
have hR : rectSource p T := integral_current_is_rectifiable_supported hI.
have hAdm := nu_deformation_compact_admissible hI.
have hK := @rectifiable_current_support R h2 n p Full hFull K T hR.
have hRep := (integral_current_normal_supported hI).1.1.1.
have hGlobalR : @is_rectifiable_current R h2 n Full hFull p T by exists K.
have hPushR := @deformation_push_rectifiable R h2 n hn k i a p T
  hk hki hi hAdm hGlobalR.
have hTube := @deformation_tube_compact R n (smooth_compact_carrier K)
  (2 * n%:R) (smooth_compact_is_compact K).
have hTS : spt p (push i p T) `<=` tube.
  apply: (@deformation_push_support R h2 n hn k i a p T _
    hk hki hi hAdm hTube).
  move=> x hx hU.
  apply: (@deformation_tube_member R n (smooth_compact_carrier K)
    x (mapAt i x) hn (@hK x hx)).
  exact: (@deformation_map_displacement R n k i a x hki hi hU ha).
split.
  apply: (rectifiable_current_interior_index hPushR) => x hx.
  exact: (@hL x (hTS x hx)).
have hM := @deformation_push_mass R h2 n hn k i a p T hRep
  hk hki hi hAdm.
have hW := @nu_deformation_compact_weight_bound R h2 n p u T hRep c
  hc (fun x hx => @hCut x (@hK x hx)).
have hNonneg : ((0 : R)%:E <= ((n%:R : R) ^+ p)%:E)%E.
  by rewrite lee_fin exprn_ge0 ?ler0n.
apply: le_trans hM _.
apply: le_trans (lee_wpmul2l hNonneg hW) _.
by rewrite muleA -EFinM.
Qed.

(** Source for [nu_deformation_compact_step_bound]: compact-cut
    affine chain with the support and mass bounds in Federer
    4.2.9, p. 407, used for the extension on p. 431. *)
Lemma nu_deformation_compact_step_bound i p (T : C p) :
  (k <= i)%N -> (i <= n)%N -> integral p T ->
  rectTarget (1 + p)%N (step i p T) /\
  (massBase (1 + p)%N (step i p T) <=
    (n%:R ^+ p.+1 * c^-1 ^+ p)%:E * massBase p T)%E.
Proof.
move=> hki hi hI.
have hR : rectSource p T := integral_current_is_rectifiable_supported hI.
have hAdm := nu_deformation_compact_admissible hI.
have hK := @rectifiable_current_support R h2 n p Full hFull K T hR.
have hRep := (integral_current_normal_supported hI).1.1.1.
have hGlobalR : @is_rectifiable_current R h2 n Full hFull p T by exists K.
have hStepR := @deformation_step_rectifiable R h2 n hn k i a p T
  hk hki hi hAdm hGlobalR.
have hTube := @deformation_tube_compact R n (smooth_compact_carrier K)
  (2 * n%:R) (smooth_compact_is_compact K).
have hTS : spt (1 + p)%N (step i p T) `<=` tube.
  apply: (@deformation_step_support R h2 n hn k i a p T _
    hk hki hi hAdm hTube).
  move=> x t hx hU ht.
  apply: (@deformation_tube_member R n (smooth_compact_carrier K)
    x _ hn (@hK x hx)).
  exact: (@deformation_segment_displacement R n k i a x t hki hi hU ha ht).
split.
  apply: (rectifiable_current_interior_index hStepR) => x hx.
  exact: (@hL x (hTS x hx)).
have hM := @deformation_step_mass R h2 n hn k i a p T hRep
  hk hki hi ha hAdm.
have hW := @nu_deformation_compact_weight_bound R h2 n p u T hRep c
  hc (fun x hx => @hCut x (@hK x hx)).
have hNonneg : ((0 : R)%:E <= ((n%:R : R) ^+ p.+1)%:E)%E.
  by rewrite lee_fin exprn_ge0 ?ler0n.
apply: le_trans hM _.
apply: le_trans (lee_wpmul2l hNonneg hW) _.
by rewrite muleA -EFinM.
Qed.
End NuDeformationCompactImages.
