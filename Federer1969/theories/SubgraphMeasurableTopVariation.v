(** Federer (1969), 4.5.9, p. 488. The top-dimensional current
    difference has local variation density |f_e-f|. The general
    measurable top-density formula also applies to the signed
    difference of the two characteristic functions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers
  CurrentSpaces CurrentDensityUP CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentPointEvaluation
  EuclideanLebesgueDimensions MeasureDensity MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws NormalTopCoefficient SubgraphCurrentStatement
  SubgraphCurrentLocalSummable SubgraphBaseTopVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMeasurableTopVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation D := (@current_test_space R h2 n setT hV n).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation top := (@normal_top_unit_vector R n).
Local Notation c := (@normal_top_coefficient R h2 n).
Local Notation rho T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hT).
Local Notation rep :=
  (@is_integration_representable_current R h2 n n setT hV).
Local Notation restriction := (@subgraph_current_restriction R h2 n).
Local Notation measurable f :=
  (is_measure_measurable_function Leb (real_total_integrand f)).

(** Source for [subgraph_measurable_top_variation]: a measurable f
    giving the test action of E^n restricted to f has the actual
    variation density |f|, as used in Federer 4.5.9, p. 488.
    The test identity implies local integrability by a bump test. *)
Lemma subgraph_measurable_top_variation (f : Z -> R) (T : C) :
  measurable f -> restriction T f -> exists hT : rep T,
  rho T hT = measure_with_density Leb
    (real_total_integrand (fun x => `|f x|)).
Proof.
move=> hf hT.
have hz : measurable (fun _ : Z => 0) := (real_total_zero_integral hm).1.
have hPair (phi : D) : exists a : R, is_measure_integral Leb
    (real_total_integrand (fun x => c phi x * f x - c phi x * 0)) a%:E.
  exists (cv T phi).
  have e : (fun x : Z => c phi x * f x - c phi x * 0) =
      (fun x => c phi x * f x).
    by apply: funext => x; rewrite mulr0 subr0.
  by rewrite e; exact: hT.
have hF := @subgraph_current_difference_density R h2 n f (fun _ => 0)
  hf hz hPair.
have e : (fun x : Z => (f x - 0) *: top) = (fun x => f x *: top).
  by apply: funext => x; rewrite subr0.
rewrite e in hF.
exact: (@subgraph_top_density_ambient_variation R h2 n f T hF hT).
Qed.

(** Source for [subgraph_top_difference_variation]: the variation of
    E^n restricted to f minus E^n restricted to g in Federer 4.5.9,
    p. 488, is Lebesgue measure weighted by the absolute difference. *)
Lemma subgraph_top_difference_variation (f g : Z -> R) (T S : C) :
  measurable f -> measurable g -> restriction T f -> restriction S g ->
  exists hT : rep (T - S), rho (T - S) hT = measure_with_density Leb
    (real_total_integrand (fun x => `|f x - g x|)).
Proof.
move=> hf hg hT hS.
apply: (@subgraph_measurable_top_variation (fun x => f x - g x) (T - S)).
  exact: subgraph_current_difference_measurable hf hg.
move=> phi.
have hI := real_total_integral_subtract hm (hT phi) (hS phi).
have e : (fun x => c phi x * f x - c phi x * g x) =
    (fun x => c phi x * (f x - g x)).
  by apply: funext => x; rewrite mulrBr.
change (is_measure_integral Leb
  (real_total_integrand (fun x => c phi x * (f x - g x)))
  (@current_point_evaluation R h2 n n setT hV phi (T - S))%:E).
rewrite e in hI.
by rewrite linearB; exact: hI.
Qed.

End SubgraphMeasurableTopVariation.
