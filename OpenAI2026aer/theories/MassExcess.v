(** OpenAI (2026), Lemma 2.2, blueprint st:measures.
    The two signed functionals and the divergence test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness MetricSubsetBackground InnerProductUP
  HomInner Bilinear NormMetric NormClassOneUP FiniteCoordinates TangentConeUP
  EuclideanSubmanifoldUP MeasureUP MeasureBasic MeasurePushforward
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness HausdorffMeasure RealSubsetIntegralGraph SummableRealArithmetic.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalIntegralDensity
  AllardFiniteTangentProjector.
From OpenAI2026aer Require Import RealIntegrals ChartLocal BaseDivergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MassExcess.
Variables (R : realType) (X : choiceType) (S : set X) (nu H : set X -> \bar R).
Variable Q : R.
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_mass_excess]: blueprint st:measures, eq:st:ML.
    The value of M is specified only for tests for which both
    integrals are finite. *)
Definition aer_mass_excess (f : X -> R) (a : R) :=
  exists b c : R, [ /\ int nu f b,
    is_measure_subset_integral H S (real_total_integrand f) c%:E & a = b - Q*c ].

(** Source for [aer_corrected_excess]: blueprint st:measures,
    eq:st:ML. The measure D is the projected tilt. *)
Definition aer_corrected_excess (D : set X -> \bar R) (f : X -> R) (a : R) :=
  exists b d : R, [ /\ aer_mass_excess f b, int D f d & a = 2*b - d ].

(** Source for [aer_mass_excess_unique]: blueprint st:measures,
    eq:st:ML and Federer (1969), 2.4.2, p. 81. *)
Lemma aer_mass_excess_unique f a b :
  aer_mass_excess f a -> aer_mass_excess f b -> a = b.
Proof.
move=> [u [v [iu iv ->]]] [x [y [ix iy ->]]].
by rewrite (EFin_inj (measure_integral_unique iu ix))
  (EFin_inj (measure_integral_unique iv iy)).
Qed.

(** Source for [aer_corrected_excess_unique]: blueprint st:measures,
    eq:st:ML and Federer (1969), 2.4.2, p. 81. *)
Lemma aer_corrected_excess_unique D f a b :
  aer_corrected_excess D f a -> aer_corrected_excess D f b -> a = b.
Proof.
move=> [u [v [iu iv ->]]] [x [y [ix iy ->]]].
by rewrite (aer_mass_excess_unique iu ix) (EFin_inj (measure_integral_unique iv iy)).
Qed.
End MassExcess.
Section DivergenceMass.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variables (U S : set X) (p : X -> X).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation base := (fun z : L => p (pos z)).

Local Notation E := (R_n R n).
Local Notation N := (inner_norm hB).
Local Notation H := (@hausdorff_measure R X m).
Local Notation nu := (measure_pushforward p mu).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypotheses (var : allard_local_varifold V)
  (surface : @is_euclidean_submanifold R n m 2 S)
  (into : forall q, U q -> S (p q)).
Variables (K : set X) (f : E -> E) (F : E -> Hom E E).
Hypotheses (ck : compact K) (ks : K `<=` S)
  (field : is_norm_class_one_field N N setT f F)
  (tang : forall y, S y -> norm_tangent_cone N S y (f y))
  (off : forall y, S y -> ~ K y -> f y = 0).

(** Source for [aer_divergence_mass]: blueprint lt:curvedvariation,
    eq:lt:cv:M. The reference term vanishes for every coefficient Q. *)
Theorem aer_divergence_mass (Q a : R) :
  is_measure_integral V
    (real_total_integrand (fun z => IP (F (base z)) (tau (base z)))) a%:E ->
  aer_mass_excess S nu H Q (@aer_base_divergence R m n S F) a.
Proof.
move=> integral; exists a,0; split; last by rewrite mulr0 subr0.
- have same : (fun z : L => IP (F (base z)) (tau (base z))) =
      (fun z : L => @aer_base_divergence R m n S F (base z)).
    apply: funext=> z.
    by rewrite /aer_base_divergence (asboolT (@into (pos z) (set_valP z))).
  rewrite same in integral.
  exact: (@aer_real_pushforward R L V var.1 X base _ a integral).
apply: (@real_subset_integral_total R X H S _ _ 0%E (fun _ _ => erefl) _).2
  (@aer_base_divergence_integral R m n S surface K f F ck ks field tang off).
by move=> y ny; rewrite /aer_base_divergence; case: asboolP.
Qed.
End DivergenceMass.
