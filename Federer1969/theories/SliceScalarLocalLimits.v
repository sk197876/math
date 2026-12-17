(** Federer (1969), 4.3.1, pp. 435, 437. Test-wise ball
    quotients of the scalar slice of a locally flat current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBallVolume AlternatingForms AlternatingZero CurrentSpaces CurrentPointEvaluation
  CurrentContraction CurrentPointEvaluation CurrentTestFormProduct
  CurrentTestFormProductLeftSupport CurrentSupportGeometry CurrentScalarCutoffs
  SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet FlatCurrentsUP
  FlatCurrentSmoothContraction CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic LipschitzUP
  MapSliceBallForm MapSliceTopAction MapSliceDefinition MapSliceImage MapSliceLocalFlat
  MapSliceContractionLaw MapSliceLimitExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarLocalLimits.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT d := (@current_test_space R h2 N U hU d).
Local Notation eval d := (@current_value R h2 N U hU d).
Local Notation tval d := (@current_test_value R h2 N U hU d).
Local Notation spt d := (@current_test_support R h2 N d U hU).
Local Notation hE d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation LocalFlat d := (@is_locally_flat_current R h2 N d U hU).
Local Notation contract a b p := (@current_contraction R h2 N a b U hU (inc a p)).
Local Notation wedge a b p q := (@current_test_form_product R h2 N a b U hU (inc a p) q).
Local Notation one := (@zero_form R X R^o 1).

(** Source for [slice_scalar_cutoff_contraction]: associativity of
    contraction by a scalar cutoff and a compact test, Federer
    4.1.7, pp. 355–356, and 4.3.1, p. 437. *)
Local Lemma slice_scalar_cutoff_contraction (T : C (k+1)) (gamma : DT 0) (psi : DT k) :
  contract k 1 psi (contract 0 (k+1) gamma T) = contract k 1 (wedge 0 k gamma psi) T.
Proof.
have h := @map_slice_contraction_compose R h2 N U hU 0 k 1 gamma psi T.
have hId := @map_slice_degree_transport_id R h2 N U hU (k+1) (esym (addnA 0 k 1)) T.
by rewrite hId in h.
Qed.

(** Source for [slice_scalar_test_contraction_flat]: test contraction
    of a locally flat current is compact flat, by the local cutoff
    definition in Federer 4.1.12, p. 368, the compact support of the
    test in 4.1.1, p. 344, and contraction in 4.1.17, p. 374. *)
Lemma slice_scalar_test_contraction_flat (T : C (k+1)) (hT : LocalFlat (k+1) T) (psi : DT k) :
  Flat 1 (contract k 1 psi T).
Proof.
have [K hK] := smooth_test_support_bound (hE k) psi.
have [gamma [W [_ [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 N U hU K.
have hFix := @map_slice_cutoff_test_fix R h2 N U hU k gamma W psi hOne (subset_trans hK hKW).
have h := @map_slice_contraction_flat R h2 N 1 k U hU (contract 0 (k+1) gamma T) psi (hT gamma).
by rewrite slice_scalar_cutoff_contraction hFix in h.
Qed.

Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 N 1 1 U Full
  hU hFull f (fun _ _ => Logic.I) hf).
Variable T : C (k+1).
Hypothesis hT : LocalFlat (k+1) T.
Local Notation Quot P hP y r := (@map_slice_ball_quotient R h2 N 1 k U hU f hf P hP y r).
Local Notation alpha := (@euclidean_unit_ball_volume R 1).

(** Source for [slice_scalar_local_test_quotient]: the compact
    top-degree image of Federer 4.3.1, p. 435, applied after
    contracting a locally flat current with the test at p. 437. *)
Definition slice_scalar_local_test_quotient (psi : DT k) (y : Y) (r : R) : R :=
  (alpha * r ^+ (1 : nat))^-1 * ((-1) ^+ (1*k) *
    map_slice_top_action (Push (contract k 1 psi T) (slice_scalar_test_contraction_flat hT psi))
      (map_slice_ball_form h2 y r)).

Local Lemma slice_scalar_local_quotient_cutoff (gamma : DT 0) (psi : DT k) y r :
  eval k (Quot (contract 0 (k+1) gamma T) (hT gamma) y r) psi =
    slice_scalar_local_test_quotient (wedge 0 k gamma psi) y r.
Proof.
rewrite map_slice_ball_quotient_value /map_slice_functional /slice_scalar_local_test_quotient
  /map_slice_image.
have hEq := @current_flat_lipschitz_pushforward_congruence R h2 N 1 1 U Full
  hU hFull f (fun _ _ => Logic.I) hf _ _
  (@map_slice_contraction_flat R h2 N 1 k U hU (contract 0 (k+1) gamma T) psi (hT gamma))
  (slice_scalar_test_contraction_flat hT (wedge 0 k gamma psi))
  (@slice_scalar_cutoff_contraction T gamma psi).
by rewrite hEq.
Qed.

(** Source for [slice_scalar_local_at_limits]: the local cutoff
    definition and the actual ball limits in Federer 4.3.1, p. 437,
    written on each compact test separately. *)
Theorem slice_scalar_local_at_limits y (Z : C k) :
  @is_map_slice_local_at R h2 N 1 k U hU f hf T hT y Z <->
    forall psi : DT k, map_slice_radial_limit
      (fun r => slice_scalar_local_test_quotient psi y r) (eval k Z psi).
Proof.
split.
- move=> hZ psi.
  have [K hK] := smooth_test_support_bound (hE k) psi.
  have [gamma [W [_ [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 N U hU K.
  have hFix := @map_slice_cutoff_test_fix R h2 N U hU k gamma W psi hOne (subset_trans hK hKW).
  have hLim := hZ gamma psi.
  have hEq : (fun r => eval k (Quot (contract 0 (k+1) gamma T) (hT gamma) y r) psi) =
      (fun r => slice_scalar_local_test_quotient psi y r).
    by apply: funext=> r; rewrite slice_scalar_local_quotient_cutoff hFix.
  by rewrite hEq current_contraction_evaluation hFix in hLim.
- move=> hZ gamma psi.
  have hLim := hZ (wedge 0 k gamma psi).
  have hEq : (fun r => eval k (Quot (contract 0 (k+1) gamma T) (hT gamma) y r) psi) =
      (fun r => slice_scalar_local_test_quotient (wedge 0 k gamma psi) y r).
    by apply: funext=> r; rewrite slice_scalar_local_quotient_cutoff.
  by rewrite hEq current_contraction_evaluation.
Qed.
End SliceScalarLocalLimits.
