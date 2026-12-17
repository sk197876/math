(** Federer (1969), 4.3.1, pp. 436–437. The pointwise
    boundary identity extends to a local slice by testing it
    after compact contraction. The only additional image
    in the contraction rule has degree n+1 in R^n and vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentBoundary
  CurrentContraction
  CurrentBoundaryContraction CurrentTestExteriorDerivative CurrentDegreeTransport CurrentDegreeTransportIdentity
  SmoothTestSpaces FlatCurrentsUP FlatCurrentUnion FlatCurrentBoundary CurrentAboveDimension
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary LipschitzUP MapSliceDefinition
  MapSliceLocalFlat
  EuclideanBallVolume MapSliceTopAction MapSliceBallForm SlicePropertiesMass SliceLocalTestLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceLocalBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R i))).
Local Notation Full := (@setT (X n)).
Local Notation hFull := (fun x : X n => fun _ : True => @norm_full_domain_interior R (X n) (NX n) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT d := (@current_test_space R h2 N U hU d).
Local Notation bd d := (@current_boundary R h2 N d U hU).
Local Notation td d := (@current_test_exterior_derivative R h2 N d U hU).
Local Notation inc d := (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU d)).
Local Notation contract a b p := (@current_contraction R h2 N a b U hU (inc a p)).
Local Notation Loc d := (@is_locally_flat_current R h2 N d U hU).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation Tr p q e := (@current_degree_transport R h2 N U hU p q e).
Variable f : X N -> X n.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Local Notation Range := (fun (x : X N) (_ : U x) => (Logic.I : True)).
Local Notation Push j := (@CurrentFlatLipschitzPushforward.value R h2 N n j U Full hU hFull f Range hf).
Local Notation hTest a b T hT psi := (@slice_local_test_contraction_flat R h2 N b a U hU T hT psi).
Local Notation Quot j T hT := (@slice_local_test_quotient R h2 N n j U hU f hf T hT).
Local Notation Slice j T hT := (@is_map_slice_local_at R h2 N n j U hU f hf T hT).

Local Lemma local_slice_boundary_quotient (T : C (k.+1+n)) (hT : Loc (k.+1+n) T)
    (hB : Loc (k+n) (bd (k+n) T)) (psi : DT k) y r :
  Quot k (bd (k+n) T) hB psi y r = (-1:R)^+n * Quot k.+1 T hT (td k psi) y r.
Proof.
pose T' := Tr _ _ (esym (addnS k n)) T.
have hTr a b (e : a=b) (Q : C a) : Loc a Q -> Loc b (Tr a b e Q).
  by case: b / e; rewrite current_degree_transport_identity.
pose hT' := hTr (k.+1+n)%N (k+n.+1)%N (esym (addnS k n)) T hT.
pose A := contract k n.+1 psi T'.
pose hA := hTest k n.+1 T' hT' psi.
pose B := contract k n psi (bd (k+n) T).
pose hB0 := hTest k n (bd (k+n) T) hB psi.
pose P := contract k.+1 n (td k psi) T.
pose hP := hTest k.+1 n T hT (td k psi).
have hD : Flat n (bd n A).
  have [K hK] := hA; exists K.
  exact: (@flat_current_boundary_supported R h2 N n U hU K A hK).
have eB := @current_boundary_contraction R h2 N k n U hU T (inc k psi).
rewrite -(@current_test_exterior_derivative_inclusion R h2 N k U hU psi)
  current_degree_transport_identity -/T' -/A -/B -/P in eB.
rewrite [P+_]addrC in eB.
pose hSum := @flat_current_linear_combination R h2 N n U hU
  ((-1:R)^+k) (bd n A) P hD hP.
have eI := @current_flat_lipschitz_pushforward_congruence R h2 N n n U Full hU hFull
  f Range hf B _ hB0 hSum eB.
rewrite (@current_flat_lipschitz_pushforward_linear R h2 N n n U Full hU hFull
  f Range hf _ _ _ hD hP) in eI.
rewrite -(@current_flat_lipschitz_pushforward_boundary R h2 N n n U Full hU hFull
  f Range hf A hA hD) in eI.
rewrite (@current_above_dimension R h2 n n.+1 (ltnSn n) Full hFull (Push n.+1 A hA))
  linear0 scaler0 add0r in eI.
have e : (-1:R)^+n * (-1:R)^+(n*k.+1) = (-1:R)^+(n*k).
  rewrite -exprD -[LHS]signr_odd -[RHS]signr_odd oddD !oddM oddS.
  by case: (odd n); case: (odd k).
rewrite /slice_local_test_quotient -/B -/hB0 -/P -/hP eI.
pose a := (euclidean_unit_ball_volume R n * r^+n)^-1.
pose I := map_slice_top_action (Push n P hP) (map_slice_ball_form h2 y r).
change (a * ((-1:R)^+(n*k) * I) = (-1:R)^+n * (a * ((-1:R)^+(n*k.+1) * I))).
by rewrite [(-1:R)^+n * (a*_)]mulrCA [(-1:R)^+n * (_*I)]mulrA e.
Qed.

(** Source for [slice_local_boundary]: the signed boundary law
    of Federer 4.3.1, p. 436, for the local slices of p. 437. *)
Theorem slice_local_boundary (T : C (k.+1+n)) (hT : Loc (k.+1+n) T)
    (hB : Loc (k+n) (bd (k+n) T)) (S : C k.+1) y :
  Slice k.+1 T hT y S -> Slice k (bd (k+n) T) hB y ((-1:R)^+n *: bd k S).
Proof.
move=> hS.
have hL := (@slice_local_at_limits R h2 N n k.+1 U hU f hf T hT y S).1 hS.
apply: (@slice_local_at_limits R h2 N n k U hU f hf (bd (k+n) T) hB y ((-1:R)^+n *: bd k S)).2=> psi.
have eF : (fun r => Quot k (bd (k+n) T) hB psi y r) =
    (fun r => (-1:R)^+n * Quot k.+1 T hT (td k psi) y r).
  by apply: funext=> r; exact: local_slice_boundary_quotient.
rewrite eF current_value_scale current_boundary_evaluation.
exact: (slice_radial_limit_scale ((-1:R)^+n) (hL (td k psi))).
Qed.
End SliceLocalBoundary.
