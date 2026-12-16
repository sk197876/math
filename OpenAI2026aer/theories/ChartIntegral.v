(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    Integration on the compact part of a chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import SmoothCompactSet NormMetric NormBoundedLinearTopology
  LipschitzUP ClassOneCompactGlobalLipschitzRepresentative EuclideanJacobianMeasurable
  PartialFunctionUP MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanClosedSupportTubeNorm
  BorelRegularMeasureUP TopologicalBorel MeasureBasic CurrentMapDifferential
  EllipticClassOneTestSupport PartialFunctionBasic Jacobian.
From Simon1983 Require Import ChartVectorDivergenceIntegral.
From Federer Require Import CurrentClassOneCompactPlateau PartialFunctionPostcomposition
  NormDifferentialLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartIntegral.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation La := (@euclidean_lebesgue_measure R m).
Variables (A K : set X) (psi : E -> V) (M : E -> H).
Hypotheses (cp : norm_class GN GV A psi 1%N)
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x))
  (compactK : compact K) (ka : K `<=` A).

(** Source for [aer_chart_lipschitz_representative]: blueprint
    lt:new-divergence, after eq:lt:div:euclid. A global Lipschitz
    representative agrees with the chart near the compact set,
    by the cutoff construction of Federer (1969), 4.1.14, p. 372. *)
Theorem aer_chart_lipschitz_representative :
  exists F : X -> Y, [ /\ is_metric_lipschitz setT F,
    forall x, K x -> F x = psi x &
    forall x, K x -> partial_function_graph (extended_euclidean_jacobian F) x
      (J (M x))%:E ].
Proof.
pose C := @Build_smooth_compact_set R E N GN A K ka
  ((inner_norm_compact_topology_iff hA K).1 compactK).
have op x (ax : A x) := (norm_class_continuous cp ax).1.
have classp := (@norm_class_firstP R E V N NV GN GV A psi).1 cp.
have [F [O [_ [co [_ [lip [cf [agree diff]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R m n A op C psi classp.
exists F; split=> // x kx; first exact (agree x (co x kx)).
have df := @current_class_one_map_differential_actual R m n setT F cf x I.
rewrite (diff x (co x kx)) (current_map_differential_unique (@dm x (@ka _ kx))) in df.
exists (J (M x)); split=> //.
by apply: (euclidean_jacobian_graph m setT F x _).2; exists (M x).
Qed.
Variables (w : E -> E) (g : Y -> R).

(** Source for [aer_chart_integral]: blueprint lt:new-divergence,
    eq:lt:div:euclid. Extend the weighted coordinate field by zero.
    The area formula and the zero integral of the divergence are
    used in the form of Simon (1983), Section 7, pp. 43, 46. *)
Theorem aer_chart_integral :
  (forall x y, K x -> K y -> psi x = psi y -> x = y) ->
  norm_class GN GN A w 1%N -> (forall x, A x -> ~ K x -> w x = 0) ->
  (forall x D, A x -> has_norm_differential N N A w x D ->
    tr D = g (psi x) * J (M x)) ->
  is_measure_subset_integral Ha (psi @` K) (real_total_integrand g) 0%E.
Proof.
move=> inj cw off trace.
have [F [lip agree jac]] := aer_chart_lipschitz_representative.
have same : psi @` K = F @` K.
  apply/seteqP; split=> _ [x kx <-]; exists x=> //; by rewrite agree.
pose u x := if `[<A x>] then w x else 0.
have onA x : A x -> u x = w x by move=> ax; rewrite /u (asboolT ax).
have offK x : ~ K x -> u x = 0 by move=> out; rewrite /u; case: asboolP=> // ax; exact: off.
have ck := (inner_norm_compact_topology_iff hA K).1 compactK.
pose C := @Build_smooth_compact_set R E N GN A K ka ck.
pose C' := @Build_smooth_compact_set R E N GN setT K (fun _ _ => I) ck.
have cu : norm_class GN GN setT u 1%N.
  apply: (@elliptic_class_one_test_whole_extension R m m A C u _ offK).
  exact: (norm_class_domain_agreement (fun x ax => esym (onA x ax)) cw).
have [D field] := (@norm_class_firstP R E E N N GN GN setT u).1 cu.
have meas : measure_measurable La K.
  exact: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
    (euclidean_lebesgue_borel_regular R m) (closed_borel_set
      (compact_closed (@metric_hausdorff R X) compactK))).
rewrite same.
apply: (@simon_7_6_compact_chart_vector_divergence R m n F K (fun x => J (M x))
  C' u D g lip meas _ jac (@subset_refl X K) field offK).
- move=> x y kx ky; by rewrite !agree //; exact: inj.
move=> x kx; have ax := @ka x kx.
rewrite (agree x kx); apply: (trace x _ ax).
have du := @norm_differential_restrict R E E N N setT A u x (D x)
  (fun _ _ => I) (norm_differential_interior (@dm x ax))
  (norm_class_one_differential field I).
exact (@norm_differential_domain_agreement R E E N N GN A u w x (D x) onA du).
Qed.
End ChartIntegral.
