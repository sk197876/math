(** Santilli (2019), Remark 2.10, pp. 1021–1022, integer order.
    On a set where a smooth function represents f, its Taylor
    polynomial gives the approximate jet at points of density one.
    The Taylor remainders and coefficients are those of Federer's
    actual higher differentials. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology Hom
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions MeasureUP
  MetricClosedBalls MetricDensityZero PartialFunctionUP MeasureRestriction
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormHigherDifferentialUP
  NormHigherSymmetricFormUP NormHigherDifferentialSymmetricForm NormTaylorCompactRemainder NormTaylorRemainderBound NormTaylorLineValues
  SymmetricForms SymmetricFormSum HomogeneousPolynomialFunctions SymmetricPolynomialEvaluation
  SymmetricPolynomialInjectivity PolynomialDiagonalNorm
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorTransform BoundedHom Graded GradedDegree.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothTaylorRecognition.
Variables (R : realType) (m l : nat).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y (N m) (N l) (hN m) (hN l)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN m) (hN l)).
Local Notation HC_on U f k := (norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) U f k).
Local Notation HC f k := (HC_on setT f k).
Local Notation HD f i x z := (has_norm_higher_differential (N m) (fun j => ev j) (fun j => ZN j) setT f i x z).
Local Notation Poly := (PolynomialFunction E Y).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).

Theorem santilli_2_10_actual_taylor_polynomial_on (U : set X) (g : E -> Y) (a : X) (k : nat) :
  U a -> HC_on U g k.+1 ->
  exists P : Poly,
    [ /\ (polynomial_degree P <= k.+1)%N, P a = g a,
      (forall i, (i <= k.+1)%N -> is_norm_higher_differential_form (N m) (fun j => ev j) (fun j => ZN j)
        U g i a (polynomial_taylor_coefficient P i a)) &
      forall epsilon : R, 0 < epsilon -> exists radius : R, 0 < radius /\
        forall x, N m (x-a) < radius -> N l (g x-P x) <= epsilon*(N m (x-a))^+k.+1 ].
Proof.
move=> Ua smooth.
have [D [D_diff remainder]] := @norm_class_higher_taylor_compact_uniform R E Y (N m) (N l) (hN m) (hN l)
  (fun i => Z i) (fun i => ev i) (fun i => ZN i) (fun i => hZ i) U g k smooth.
have witness (i : nat) : exists phi : S_m E Y i,
    (i <= k.+1)%N -> forall u, ev i u (D i a) = phi [tuple u j | j < i].
  case ir: (i <= k.+1)%N; last by exists 0.
  have [phi [eval_phi _]] := @norm_higher_differential_symmetric_form_exists R i E Y (N m) (N l) (hN m) (hN l)
    (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) U g a (D i a) (D_diff i ir a Ua).
  exists phi=> _ u; rewrite eval_phi; congr (ev i _ (D i a)).
  by apply/ffunP=> j; rewrite ffunE tnth_mktuple.
pose phi i := projT1 (cid (witness i)).
have evaluations i : (i <= k.+1)%N -> forall u, ev i u (D i a) = phi i [tuple u j | j < i].
  exact: projT2 (cid (witness i)).
pose forms : S_star E Y := \sum_(i < k.+2) sform_include (phi i).
have form_bound : grade_bounded (S_star_grading E Y) forms k.+2 := sform_finite_sum_bound _.
have components i (ir : (i <= k.+1)%N) : sform_component i forms = phi i.
  apply: (@sform_finite_sum_component R E Y k.+2 phi i).
  by rewrite ltnS.
pose P := polynomial_from_forms (symmetric_taylor_transform forms (-a)).
have degree_P : (polynomial_degree P <= k.+1)%N.
  rewrite /P (polynomial_degree_from_forms (@pchar_num R)).
  exact: (graded_degree_le_of_bound (symmetric_taylor_transform_bound (@pchar_num R) _ form_bound)).
have value x : P x = norm_taylor_value (fun i => ev i) D a (x-a) k.+1.
  rewrite /P polynomial_from_formsE (symmetric_taylor_transform_value (@pchar_num R)) addrC
    (symmetric_polynomial_value_bound _ form_bound) /norm_taylor_value.
  apply: eq_bigr=> i _.
  have ir : (i <= k.+1)%N := leq_ord i.
  rewrite (components i ir) sform_polynomial_diagonal_value (evaluations i ir).
  have tuple_eq : [tuple ([ffun _ : 'I_i => x-a] j) | j < i] = [tuple x-a | j < i].
    by apply: eq_from_tnth=> j; rewrite !tnth_mktuple ffunE.
  by rewrite tuple_eq.
have coefficient i (ir : (i <= k.+1)%N) :
    polynomial_taylor_coefficient P i a = phi i.
  rewrite /polynomial_taylor_coefficient /P (polynomial_from_formsK (@pchar_num R))
    (symmetric_taylor_transform_add (@pchar_num R)) addNr.
  have equal : symmetric_taylor_transform forms 0 = forms.
    apply: (symmetric_polynomial_injective (@pchar_num R)); apply: funext=> x.
    by rewrite (symmetric_taylor_transform_value (@pchar_num R)) add0r.
  by rewrite equal (components i ir).
have compact_point : compact [set (a : real_norm_metric_space (hN m))] := compact_set1 (x:=a).
have error epsilon : 0 < epsilon -> exists radius : R, 0 < radius /\
    forall x, N m (x-a) < radius -> N l (g x-P x) <= epsilon*(N m (x-a))^+k.+1.
  move=> epsilon0.
  have centre_in_U : [set a] `<=` U by move=> y ->.
  have [radius [radius0 bound]] := remainder [set a] compact_point centre_in_U epsilon epsilon0.
  exists radius; split=> // x close.
  have [_ estimate] := bound a (x-a) erefl close.
  have at_x : a+(x-a) = x by rewrite addrC subrK.
  rewrite at_x -value in estimate.
  have factor : 1 <= ((k.+1)`!%:R : R) by rewrite ler1n fact_gt0.
  have lower := @ler_wpM2l R (N l (g x-P x)) (inner_norm_nonnegative (@euclidean_inner_productP R l) _) _ _ factor.
  by rewrite mulr1 in lower; exact: le_trans lower estimate.
have at_centre : P a = g a.
  have [radius [radius0 bound]] := error 1 ltr01.
  have close : N m (a-a) < radius by rewrite subrr inner_norm0.
  have eq_norm := bound a close.
  rewrite subrr inner_norm0 expr0n mulr0 in eq_norm.
  apply/eqP; rewrite eq_sym -subr_eq0 -(@inner_norm_eq0 R (R_n R l) _ (@euclidean_inner_productP R l)).
  by rewrite eq_le eq_norm inner_norm_nonnegative.
exists P; split=> // i ir.
exists (D i a); split; first exact: (D_diff i ir a Ua).
by move=> u; rewrite (coefficient i ir) -(evaluations i ir).
Qed.

Theorem santilli_2_10_actual_taylor_polynomial (g : E -> Y) (a : X) (k : nat) :
  HC g k.+1 ->
  exists P : Poly,
    [ /\ (polynomial_degree P <= k.+1)%N, P a = g a,
      (forall i, (i <= k.+1)%N -> is_norm_higher_differential_form (N m) (fun j => ev j) (fun j => ZN j)
        setT g i a (polynomial_taylor_coefficient P i a)) &
      forall epsilon : R, 0 < epsilon -> exists radius : R, 0 < radius /\
        forall x, N m (x-a) < radius -> N l (g x-P x) <= epsilon*(N m (x-a))^+k.+1 ].
Proof. exact: (@santilli_2_10_actual_taylor_polynomial_on setT g a k I). Qed.

Theorem santilli_2_10_recognise_integer_jet (A C : set X) (f g : E -> Y) (a : X) (k : nat) :
  (0 < m)%N -> (0 < l)%N -> HC g k.+1 -> C `<=` A -> C a -> (forall x, C x -> f x = g x) ->
  @santilli_2_3_density_zero R m (~` C) a ->
  exists P : Poly,
    @santilli_2_3_polynomial_candidate R m l A f a k.+1 0 P /\
    forall i, (i <= k.+1)%N -> is_norm_higher_differential_form (N m) (fun j => ev j) (fun j => ZN j)
      setT g i a (polynomial_taylor_coefficient P i a).
Proof.
move=> m0 l0 smooth C_A Ca agrees density.
have [P [degree_P value_P coefficients error]] := @santilli_2_10_actual_taylor_polynomial g a k smooth.
exists P; split; last exact: coefficients.
split; first exact: degree_P.
split; first by move=> _; rewrite agrees // value_P.
split; last by rewrite ltxx.
move=> _ epsilon epsilon0.
have [radius [radius0 estimate]] := error epsilon epsilon0.
apply: (@metric_restricted_density_zero_local_mono R X m L _ (~` C) a LM _ density).
exists radius; split=> // x close [[Ax different] exceeds] Cx.
have power0 : 0 < (N m (x-a))^+k.+1.
  rewrite exprn_gt0 // inner_norm_gt0 subr_eq0; exact/eqP.
have norm_near : N m (x-a) < radius by move: close; rewrite metric_sym inner_metric_distanceE.
have small := estimate x norm_near.
move: exceeds; rewrite /mkset (agrees x Cx) ltr_pdivlMr //.
by move=> too_large; move: (lt_le_trans too_large small); rewrite ltxx.
Qed.

End SmoothTaylorRecognition.
