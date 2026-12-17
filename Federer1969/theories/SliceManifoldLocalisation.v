(** Federer (1969), 4.3.13, p. 452: use a finite smooth partition
    on the compact input support to slice in target charts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates AlternatingForms
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentContraction
  CurrentContractionLeftLinear CurrentContractionSupport CurrentTestContractionSupport
  CurrentScalarCutoffs CurrentScalarSupportPlateau FlatCurrentScalarClosure
  FlatCurrentsUP FlatCurrentFinite SmoothCompactSet SmoothTestSpaces
  SmoothTestEvaluation SmoothMultiplierUP SmoothCompactPartitionUP CompactSupportFunctionUP
  FiniteNormSmoothPartitionExistence SmoothPartitionCompactSelection
  SmoothTestScalarMultiplier SmoothTestFiniteDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldLocalisation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Y0 := (A_m X R^o 0%N).
Local Notation NY0 := (@current_form_comass R h2 N 0%N).
Local Notation hNY0 := (@current_form_comass_real_norm R h2 N 0%N).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E0 := (@current_smooth_space R h2 N U hU 0%N).
Local Notation ev0 := (@current_smooth_value R h2 N U hU 0%N).
Local Notation hE0 := (@current_smooth_space_laws R h2 N U hU 0%N).
Local Notation DT0 := (@current_test_space R h2 N U hU 0%N).
Local Notation inc0 := (smooth_test_inclusion hE0).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation flat := (@is_flat_current R h2 N m U hU).
Local Notation supp := (@current_support R h2 N U hU m).
Local Notation contract gamma := (@current_contraction R h2 N 0%N m U hU (inc0 gamma)).

(** Source for [slice_manifold_flat_partition]: the coordinate
    construction in Federer 4.3.13, p. 452, can use a finite smooth
    partition on the compact input. The partition comes from
    3.1.13, pp. 224–226, in the form used in 4.1.1, p. 345.
    Scalar contraction preserves flatness by 4.1.12, p. 368. *)
Theorem slice_manifold_flat_partition (Phi : set (set XT)) (T : C) :
  (forall W, Phi W -> open W) -> (\bigcup_(W in Phi) W) = U -> flat T ->
  exists (J : choiceType) (I : {fset J}) (W : I -> set XT) (S : I -> C),
    T = \sum_(i : I) S i /\ forall i, Phi (W i) /\ flat (S i) /\ supp (S i) `<=` (supp T `&` W i).
Proof.
move=> hOpen hCover [K hTK].
have hFlat : flat T := ex_intro _ K hTK.
have hTKs := @flat_current_supported_support R h2 N m U hU K T hTK.
have [J [A [v [_ [hPartition hAssigned]]]]] := @finite_norm_smooth_partition_exists R
  X NX hNX N (@coordinate_basis R N) (@coordinate_basisP R N) Phi hOpen.
rewrite hCover in hPartition.
have [gamma [G [hG [hKG [hGU hOne]]]]] := @current_compact_scalar_cutoff R h2 N U hU K.
have hTgamma := @current_scalar_support_plateau R h2 N m U hU T (inc0 gamma) G
  hG (fun x hx => hKG x (hTKs x hx)) hGU hOne.
have [K0 hGamma] := smooth_test_support_bound hE0 gamma.
have [I [hI hInactive]] := smooth_partition_compact_active_selection hPartition K0.
have hAssign (i : I) : exists W : set XT, Phi W /\
    @real_function_support R XT (v (val i)) `<=` W.
  exact: (hAssigned (val i) (hI (val i) (valP i))).
have [W hW] := choice hAssign.
pose hSmooth (i : I) k := @norm_class_open_restriction R X R^o NX (fun t : R^o => `|t|)
  hNX (@scalar_absolute_value_norm R) (fun _ => True) U (v (val i)) k (fun _ _ => Logic.I) hU
  (@smooth_partition_global_class R X NX hNX U J A v hPartition
    (val i) (hI (val i) (valP i)) k).
pose mult (i : I) : Hom DT0 DT0 := @smooth_test_scalar_multiplier R X Y0 NX NY0 hNX hNY0
  U E0 ev0 hE0 (v (val i)) (hSmooth i).
have hMult i : is_smooth_multiplier U (@current_test_value R h2 N U hU 0%N)
    (v (val i)) (mult i).
  exact: smooth_test_scalar_multiplier_laws.
have hGammaSum := @smooth_test_finite_partition_identity R X Y0 NX NY0 hNX hNY0 U E0 ev0 hE0
  J A v hPartition K0 I hI hInactive mult hMult gamma hGamma.
have hLinear : linear (fun q : DT0 => contract q T).
  move=> c q p.
  rewrite (linearP inc0).
  exact: (@current_contraction_left_linear R h2 N 0%N m U hU T c (inc0 q) (inc0 p)).
pose Q : Hom DT0 C := @HomMap R DT0 C (fun q => contract q T) (introT (asboolP _) hLinear).
pose S (i : I) := Q (mult i gamma).
have hSum := congr1 Q hGammaSum.
rewrite linear_sum in hSum.
exists J, I, W, S; split.
- exact: etrans hTgamma (esym hSum).
- move=> i; split; first exact: (hW i).1.
  split; first exact: (@flat_current_scalar_multiplier R h2 N m U hU (mult i gamma) T hFlat).
  move=> x hx; split.
  - exact: (@current_contraction_support_subset R h2 N 0%N m U hU (inc0 (mult i gamma)) T x hx).
  - apply: (hW i).2.
    apply: (@smooth_test_scalar_multiplier_support R X Y0 NX NY0 hNX hNY0 U E0 ev0 hE0
      (v (val i)) (hSmooth i) gamma x).
    exact: (@current_contraction_test_support_subset R h2 N 0%N m U hU (mult i gamma) T x hx).
Qed.
End SliceManifoldLocalisation.
