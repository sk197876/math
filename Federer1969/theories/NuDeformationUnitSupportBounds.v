(** Federer (1969), 4.2.26, p. 431. The four cubical
    limits have the supports printed in 4.2.9(4), p. 406,
    with modular support on both sides. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentSupportGeometry
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  CubicalRetractionSymmetry EuclideanClosedSupportTube
  AdmissibleDeformationUP DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremSupport DeformationTheoremDecomposition
  FlatChainsModNuCongruence
  NuDeformationApproximationSupportSequence NuDeformationUnitImages
  NuDeformationUnitSupport NuDeformationUnitMassLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitSupportBounds.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables nu j : nat.
Local Notation m := j.+1.
Hypothesis hj : (j < n)%N.
(** Source for [hnUnitSupportBounds]: Federer 4.2.26, p. 431,
    positive input degree forces positive ambient dimension. *)
Let hnUnitSupportBounds : (0 < n)%N := leq_trans (ltn0Sn j) hj.
(** Source for [hjUnitSupportBounds]: Federer 4.2.26, p. 431,
    the boundary degree is at most the ambient dimension. *)
Let hjUnitSupportBounds : (j <= n)%N := ltnW hj.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation sptNu p := (@nu_support R h2 n Full hFull nu p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation IF p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation r := ((2 * n%:R)%R : R).
Local Notation q := (@nu_deformation_approximation_error R).
Variable L : smooth_compact_set hNX Full.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation adm p := (@is_admissible_current R h2 n (@deformation_weight R
  n p a) p).
Local Notation push p := (@deformation_push R h2 n p p a p).
Local Notation step p := (@deformation_step R h2 n p p a p).
Local Notation chain p := (@deformation_chain R h2 n p a p).
Local Notation limR p :=
  (@nu_deformation_supported_rectifiable_limit R h2 n Full hFull nu p L).
Variable T P Q : C m.
Variable S : C m.+1.
Variables Rs : nat -> C m.
Variables Bs : nat -> C j.
Variable phi : nat -> nat.
Hypothesis hPhi : forall i, (i <= phi i)%N.
Hypothesis hT : IF m T.
Hypotheses (hR : forall i, adm m (Rs i)) (hB : forall i, adm j (Bs i)).
Hypothesis hRS : forall i,
  spt m (Rs i) `<=` tube (sptNu m T) (q (phi i)).
Hypothesis hBS : forall i,
  spt j (Bs i) `<=` tube (sptNu j (bd j T)) (q (phi i)).
Hypotheses (hP : limR m P (fun i => push m (Rs i) - step j (Bs i)))
  (hPB : limR j (bd j P) (fun i => push j (Bs i)))
  (hQ : limR m Q (fun i => chain j (Bs i)))
  (hS : limR m.+1 S (fun i => chain m (Rs i))).

(** Source for [nu_deformation_positive_unit_support]:
    support theorem of the modular deformation, Federer
    4.2.26, p. 431 and 4.2.9(4), p. 406, at unit scale. *)
Lemma nu_deformation_positive_unit_support :
  sptNu m P `|` sptNu m.+1 S `<=` tube (sptNu m T) r /\
  sptNu j (bd j P) `|` sptNu m Q `<=` tube (sptNu j (bd j T)) r.
Proof.
have hBIF := @nu_global_boundary_integral_flat R h2 n Full hFull j T hT.
have hBSub := @nu_deformation_boundary_support R h2 n nu j T.
have hRZ i : compact [set x : XT | spt m (Rs i) x].
  exact: (admissible_current_degree (hR i)).1.2.
have hBZ i : compact [set x : XT | spt j (Bs i) x].
  exact: (admissible_current_degree (hB i)).1.2.
have hTop i := @nu_deformation_unit_images_support R h2 n hnUnitSupportBounds
  m m hj
  (leqnn m) hj a ha (Rs i) (hR i) (hRZ i).
have hLower i := @nu_deformation_unit_images_support R h2 n
  hnUnitSupportBounds j j hjUnitSupportBounds
  (leqnn j) hjUnitSupportBounds a ha (Bs i) (hB i) (hBZ i).
have hRM i : tube (spt m (Rs i)) r `<=` tube (tube (sptNu m T) (q (phi i))) r.
  move=> x hx.
  exact (@euclidean_closed_support_tube_mono R n (spt m (Rs i))
    (tube (sptNu m T) (q (phi i))) r r (@hRS i) (lexx r) x hx).
have hBM i : tube (spt j (Bs i)) r `<=` tube (tube (sptNu j (bd j T)) (q (phi
  i))) r.
  move=> x hx.
  exact (@euclidean_closed_support_tube_mono R n (spt j (Bs i))
    (tube (sptNu j (bd j T)) (q (phi i))) r r (@hBS i) (lexx r) x hx).
have hBoth i : tube (tube (sptNu j (bd j T)) (q (phi i))) r `<=`
    tube (tube (sptNu m T) (q (phi i))) r.
  apply: (@euclidean_closed_support_tube_mono R n _ _ _ _ _ (lexx r)).
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hBSub (lexx _)).
have hPushM i : spt m (push m (Rs i)) `<=`
    tube (tube (sptNu m T) (q (phi i))) r.
  by have [h _ _] := hTop i; exact: subset_trans h (hRM i).
have hStepJ i : spt m (step j (Bs i)) `<=`
    tube (tube (sptNu m T) (q (phi i))) r.
  have [_ h _] := hLower i.
  exact: subset_trans h (subset_trans (hBM i) (hBoth i)).
have hRawP i : spt m (push m (Rs i) - step j (Bs i)) `<=`
    tube (tube (sptNu m T) (q (phi i))) r.
  exact: (@deformation_support_sub R h2 n m _ _ _ (hPushM i) (hStepJ i)).
have hRawS i : spt m.+1 (chain m (Rs i)) `<=`
    tube (tube (sptNu m T) (q (phi i))) r.
  by have [_ _ h] := hTop i; exact: subset_trans h (hRM i).
have hRawQ i : spt m (chain j (Bs i)) `<=`
    tube (tube (sptNu j (bd j T)) (q (phi i))) r.
  by have [_ _ h] := hLower i; exact: subset_trans h (hBM i).
have hRawB i : spt j (push j (Bs i)) `<=`
    tube (tube (sptNu j (bd j T)) (q (phi i))) r.
  by have [h _ _] := hLower i; exact: subset_trans h (hBM i).
have hTransfer p d (U0 : C p) (V0 : C d) (Y : nat -> C d) : IF p U0 ->
    limR d V0 Y ->
    (forall i, spt d (Y i) `<=` tube (tube (sptNu p U0) (q (phi i))) r) ->
    sptNu d V0 `<=` tube (sptNu p U0) r.
  move=> hI [hVI [hYI hLim]] hY.
  exact: (@nu_deformation_primary_limit_support R h2 n nu p d L U0 V0 Y phi
    hI hVI (fun i => rectifiable_current_is_integral_flat_supported (hYI i))
    hLim hPhi hY).
split=> x [hx|hx].
- exact: (@hTransfer _ _ _ _ _ hT hP hRawP x hx).
- exact: (@hTransfer _ _ _ _ _ hT hS hRawS x hx).
- exact: (@hTransfer _ _ _ _ _ hBIF hPB hRawB x hx).
exact: (@hTransfer _ _ _ _ _ hBIF hQ hRawQ x hx).
Qed.
End NuDeformationUnitSupportBounds.
