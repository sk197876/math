(** Federer (1969), 4.3.1, p. 437. Transfer the compact slice
    support law to the original locally flat cutoff definition, and
    derive locality on the whole fibre. This serves 4.3.14, p. 453. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassZeroTopology
  InnerNorm HilbertFormCompactness LipschitzUP OpenLocalLipschitzCompact
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation CurrentSpaces CurrentSupportGeometry
  CurrentWholeSupportClosed CurrentSupportAgreement
  CurrentSupportExtensionality CurrentTestFormProduct CurrentContraction
  CurrentContractionSupport FlatCurrentsUP FlatCurrentUnion CurrentScalarCutoffs
  MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat SlicePropertiesFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceLocalFibreSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation spt d := (@current_support R h2 N U hU d).
Local Notation tspt d := (@current_test_support R h2 N d U hU).
Local Notation DT d := (@current_test_space R h2 N U hU d).
Local Notation hE d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation L d := (@is_locally_flat_current R h2 N d U hU).
Local Notation m := (k+n)%N.
Local Notation Cut d gamma := (@current_contraction R h2 N 0 d U hU
  (smooth_test_inclusion (hE 0) gamma)).
Variables (f : X -> Y) (hf : @is_locally_metric_lipschitz R XT YT U f).
Local Notation At T hT y Z := (@is_map_slice_local_at R h2 N n k U hU f hf T hT y Z).

(** Federer (1969), 4.3.1, p. 437, applies the compact support law
    to the defining cutoffs. Each test is fixed by a compact scalar
    cutoff equal to one near its support, by 4.1.7, p. 358. *)
Lemma slice_local_fibre_support (T : C m) (hT : L m T) y (Z : C k) :
  At T hT y Z -> spt k Z `<=` f @^-1` [set y] `&` spt m T.
Proof.
move=> hZ x hx.
pose E := f @^-1` [set y] `&` spt m T.
have hf0 := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU hf.
have hfC : continuous (fun z : XT => (f z : YT)).
  move=> z; exact: (@norm_class_zero_continuous_at R X Y NX NY hNX hNY U f z hf0 Logic.I).
have hyC : @closed YT [set y].
  apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
have hEclosed : @closed XT E := closedI
  ((@continuous_closedP XT YT f).1 hfC _ hyC)
  (@current_whole_support_closed R h2 N m hU T).
apply: contrapT=> hOff; apply: hx.2.
exists (~` E); split; last exact hOff.
split; first exact: closed_openC hEclosed.
move=> psi hPsi.
have [K hK] := smooth_test_support_bound (hE k) psi.
have [gamma [W [_ [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 N U hU K.
have hFix := @map_slice_cutoff_test_fix R h2 N U hU k gamma W psi hOne
  (subset_trans hK hKW).
have hSupp := @federer_4_3_1_slice_support R h2 N n U hU f hf k
  (Cut m gamma T) (hT gamma) y (Cut k gamma Z) (hZ gamma).
have hCut := @current_contraction_support_subset R h2 N 0 m U hU
  (smooth_test_inclusion (hE 0) gamma) T.
have hZero := @current_test_disjoint_support_zero R h2 N k U hU (Cut k gamma Z) psi.
have hVal := hZero (fun z hz hzp => hPsi z hzp (conj (hSupp z hz).1
  (hCut z (hSupp z hz).2))).
by rewrite current_contraction_evaluation hFix in hVal.
Qed.

(** Federer (1969), 4.3.1, p. 437, and the difference of slices
    in 4.3.2(4), p. 439. Apply the compact linearity to every cutoff. *)
Lemma slice_local_at_difference (T S : C m) (hT : L m T) (hS : L m S)
    (hD : L m (T-S)) y (Z W : C k) :
  At T hT y Z -> At S hS y W -> At (T-S) hD y (Z-W).
Proof.
move=> hZ hW gamma.
have eT : Cut m gamma (T-S) = (-1:R) *: Cut m gamma S + Cut m gamma T.
  by rewrite linearB scaleN1r addrC.
have eZ : Cut k gamma (Z-W) = (-1:R) *: Cut k gamma W + Cut k gamma Z.
  by rewrite linearB scaleN1r addrC.
rewrite eZ.
exact: (@slice_at_linear R h2 N n U hU f hf k (-1)
  (Cut m gamma S) (Cut m gamma T) (Cut m gamma (T-S))
  (hS gamma) (hT gamma) (hD gamma) y (Cut k gamma W) (Cut k gamma Z)
  eT (hW gamma) (hZ gamma)).
Qed.

(** Federer (1969), 4.3.1, p. 437, combined with the difference law
    used in 4.3.2(4), p. 439. If two currents agree on a neighbourhood
    of the fibre, the support of the sliced difference is empty. *)
Lemma slice_local_fibre_agreement (T S : C m) (hT : L m T) (hS : L m S)
    y (Z W : C k) : f @^-1` [set y] `<=` ~` spt m (T-S) ->
  At T hT y Z -> At S hS y W -> Z = W.
Proof.
move=> hOff hZ hW.
have hD : L m (T-S).
  rewrite -scaleN1r addrC.
  exact: locally_flat_current_linear_combination hS hT.
have hAt := @slice_local_at_difference T S hT hS hD y Z W hZ hW.
have hSupp := @slice_local_fibre_support (T-S) hD y (Z-W) hAt.
have hZero : Z-W = 0.
  apply: (@current_empty_support_iff_zero R h2 N k U hU (Z-W)).1=> x hx.
  have [hF hSuppD] := hSupp x hx.
  exact: hOff x hF hSuppD.
by apply/eqP; rewrite -subr_eq0 hZero.
Qed.
End SliceLocalFibreSupport.
