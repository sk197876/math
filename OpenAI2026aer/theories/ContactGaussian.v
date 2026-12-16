(** OpenAI (2026), Lemma 4.1. The periodised Gaussian
    is the nonnegative lattice sum of the Euclidean kernel
    of Lemma 2.8. The sum factors into one-dimensional sums. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology
  ereal set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates.
From Federer Require Import RealExponentialUP RealExponentialSealed
  GaussianProductIntegrand RealPower RealPowerContinuity CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP NonnegativeSum
  NonnegativeSumSupport NonnegativeSumScale.
From OpenAI2026aer Require Import GaussianKernel ContactScalar ContactCell
  ContactCountableProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Gaussian.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation V := [the metricType R of X].
Local Notation G := (@aer_contact_scalar R).
Local Notation E := (@RealExponential.exponential R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation pow := (@real_power R).

(** Source for [aer_contact_normalisation]: blueprint ct:new-kernels.
    The scalar factors already include the inverse scale. *)
Definition aer_contact_normalisation := pow (2*pi) (-(n%:R/2)).
Local Notation c := aer_contact_normalisation.

(** Source for [aer_contact_euclidean_gaussian]: blueprint ct:new-kernels.
    Use the coordinate expression for the squared norm and
    the exponential addition law. *)
Lemma aer_contact_euclidean_gaussian (x : X) (s : R) :
    @aer_gaussian R V 0 s n x = c * \prod_i G (x i) s.
Proof.
have eq : -((mdist (0 : X) x / s)^+2 / 2) =
    \sum_i -((x i/s)^+2/2).
  rewrite inner_metric_distanceE sub0r inner_normN exprMn inner_norm_sqr
    /euclidean_inner_product !mulr_suml -sumrN.
  by apply: eq_bigr=> i _; rewrite exprMn expr2.
rewrite /aer_gaussian eq real_exponential_finite_sum
  /G /aer_contact_bell big_split /= prodr_const card_ord exprVn.
by rewrite mulrA.
Qed.

Variable l : R.
Local Notation v := (@aer_contact_lattice_vector R n l).

(** Source for [aer_contact_gaussian_sum]: blueprint ct:new-kernels.
    Sum over all integer vectors, before asserting finiteness. *)
Definition aer_contact_gaussian_sum (y : X * line) :=
  nonnegative_sum (@setT lattice)
    (fun z => (@aer_gaussian R V 0 y.2 n (y.1+v z))%:E).

(** Source for [aer_contact_gaussian]: blueprint ct:new-kernels.
    The real value of the periodised Gaussian. Finiteness of
    the sum is proved at every positive scale. *)
Definition aer_contact_gaussian (y : X * line) : line :=
  fine (aer_contact_gaussian_sum y).

(** Source for [aer_contact_factorisation]: blueprint ct:new-periodised.
    If the scalar lattice sums equal the numbers b i, the
    full Gaussian sum equals their normalised product. *)
Theorem aer_contact_factorisation (x : X) (s : R) (b : 'I_n -> R) :
    0 < s ->
    (forall i, nonnegative_sum setT (fun z : int =>
      (G (x i + z%:~R * l) s)%:E) = (b i)%:E) ->
    aer_contact_gaussian_sum (x,s) = (c * \prod_i b i)%:E.
Proof.
move=> sp sums.
pose g (i : 'I_n) (j : int) := G (x i + j%:~R * l) s.
pose h (z : lattice) := \prod_i g i (z i).
have pos i j : 0 <= g i j := ltW (@aer_contact_scalar_positive R _ _ sp).
have total := @aer_contact_lattice_sum R n g b pos sums.
have c0 : 0 <= c := real_power_nonnegative _ _.
have hp z : 0 <= h z by apply: prodr_ge0=> i _; exact: pos.
rewrite EFinM -total -nonnegative_sum_scale //; last first.
  by move=> z _; rewrite lee_fin; exact: hp.
apply: nonnegative_sum_ext=> z _.
rewrite /= aer_contact_euclidean_gaussian EFinM.
congr (_ * _)%E; congr (_%:E).
by apply: eq_bigr=> i _; rewrite /v !ffunE.
Qed.
End Gaussian.
