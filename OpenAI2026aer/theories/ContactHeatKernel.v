(** OpenAI (2026), Lemma 4.1. Construct the periodised
    Gaussian heat kernel on each closed strip of positive
    scales and identify it with the lattice sum. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal
  topology ereal set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateTopology EuclideanLebesgueHaar FiniteCoordinates.
From Federer Require Import RealExponentialUP RealExponentialSealed
  GaussianProductIntegrand RealPower RealPowerContinuity CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP NonnegativeSum
  NonnegativeSumSupport NonnegativeSumScale.
From OpenAI2026aer Require Import GaussianKernel ContactScalar ContactCell
  ContactCountableProduct.
From OpenAI2026aer Require Import ContactProducts ContactHeat ContactProductHeat
  ContactSeries ContactTail ContactRegular ContactLine ContactPenalty
  ContactIntegerSum ContactGaussian ContactLarge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Periodisation.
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

Variables a l : R.
Local Notation c := (@aer_contact_normalisation R n).
Local Notation P := (@aer_contact_product R n c).
Local Notation Q := (@aer_contact_factor_change R n c).
Local Notation total := (@aer_contact_gaussian_sum R n l).
Local Notation kernel := (@aer_contact_gaussian R n l).

(** Source for [aer_contact_periodised_heat]: blueprint ct:new-periodised.
    The kernel is extended continuously below the strip. Its
    derivatives and oscillation estimates hold with no extra
    hypotheses on the period or the dimension. *)
Theorem aer_contact_periodised_heat :
    0 < a -> 0 < l -> exists k p q, @aer_contact_heat R n a k p q /\
      @aer_contact_periodic_kernel R n l k /\ @aer_contact_oscillation R n k /\
      forall x s, a <= s -> total (x,s) = (k (x,s))%:E.
Proof.
move=> ap lp.
have [f [p [q h]]] := @aer_contact_line_exists R a l ap lp.
have [per _ _ cf cp cq dx dxx dt] := h.
exists (P f), (Q f p), (Q f q).
split.
- exact (@aer_contact_product_heat R n c f cf a p q cp cq dx dxx dt).
split.
- exact (@aer_contact_product_periodic R n c f a l ap per).
split.
- exact (@aer_contact_product_oscillation R n c f a l ap lp per).
move=> x s as'; have sp := lt_le_trans ap as'.
apply: (@aer_contact_factorisation R n l x s (fun i => f (x i,s)) sp).
move=> i; apply: (@aer_contact_integer_sum R l (x i) s sp (f (x i,s))).
have cv := @aer_contact_periodisation_point R a l ap G f per (x i) s.
have h' : a/2 <= s by lra.
by rewrite /aer_contact_partial /aer_contact_floor /= (max_r h') in cv.
Qed.

End Periodisation.

Section Finiteness.
Variable R : realType.
Variable n : nat.
Variable l : R.
Local Notation line := (real_line_metric R).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation V := [the metricType R of X].
Local Notation J := {ffun 'I_n -> int}.
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation total := (@aer_contact_gaussian_sum R n l).
Local Notation kernel := (@aer_contact_gaussian R n l).

(** Source for [aer_contact_gaussian_finite]: blueprint ct:new-kernels.
    The nonnegative sum is finite at every positive scale. *)
Theorem aer_contact_gaussian_finite x s :
    0 < l -> 0 < s -> total (x,s) = (kernel (x,s))%:E.
Proof.
move=> lp sp.
have [k [p [q [_ [_ [_ eq]]]]]] := @aer_contact_periodised_heat R n s l sp lp.
by rewrite /kernel (eq x s (lexx _)).
Qed.

(** Source for [aer_contact_gaussian_positive]: blueprint ct:new-kernels.
    The term at lattice index zero is strictly positive. *)
Theorem aer_contact_gaussian_positive x s :
    0 < l -> 0 < s -> 0 < kernel (x,s).
Proof.
move=> lp sp.
pose z : J := [ffun _ => 0].
have h := @nonnegative_sum_term R J setT
  (fun i => (@aer_gaussian R V 0 s n (x+v i))%:E) z I.
change (is_true ((@aer_gaussian R V 0 s n (x+v z))%:E <= total (x,s))%E) in h.
rewrite (@aer_contact_gaussian_finite x s lp sp) lee_fin in h.
exact (lt_le_trans (@aer_gaussian_positive R V 0 s n sp _) h).
Qed.

(** Source for [aer_contact_gaussian_continuous]: blueprint ct:new-kernels.
    Fixing the scale gives a continuous spatial function. *)
Theorem aer_contact_gaussian_continuous s :
    0 < l -> 0 < s -> continuous (fun x : X => kernel (x,s)).
Proof.
move=> lp sp.
have [k [p [q [heat [_ [_ eq]]]]]] := @aer_contact_periodised_heat R n s l sp lp.
have same : (fun x : X => kernel (x,s)) = (fun x : X => k (x,s)).
  by apply: funext=> x; rewrite /kernel (eq x s (lexx _)).
rewrite same.
have pair : continuous (fun x : X => (x,(s : line))).
  apply: topological_pair_continuous; last exact: cst_continuous.
  by move=> x; exact: cvg_id.
move=> x; exact (@continuous_comp X (X * line)%type line _ k x (pair x)
  (@aer_contact_heat_continuous R n s k p q heat (x,s))).
Qed.

(** Source for [aer_contact_gaussian_periodic]: blueprint ct:new-kernels.
    Lattice translations leave every positive-scale Gaussian
    unchanged. *)
Theorem aer_contact_gaussian_periodic s :
    0 < l -> 0 < s -> forall x z, kernel (x+v z,s) = kernel (x,s).
Proof.
move=> lp sp x z.
have [k [p [q [_ [per [_ eq]]]]]] := @aer_contact_periodised_heat R n s l sp lp.
by rewrite /kernel (eq _ s (lexx _)) (eq x s (lexx _)) per.
Qed.
End Finiteness.
