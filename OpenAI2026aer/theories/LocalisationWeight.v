(** OpenAI (2026), Lemma 4.2. Scaling and translation
    of periodic functions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd.
From OpenAI2026aer Require Import GaussianKernel ContactCell.
From Federer Require Import CompactMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationWeight.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation d u := (mdist (0 : X) u).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation v := (@aer_contact_lattice_vector R n).

(** Source for [aer_localisation_period_bound]: blueprint
    ct:localization. Only the bound at unit scale on the unit
    cube will be used. *)
Lemma aer_localisation_period_bound (f : X -> line) :
  continuous f -> (forall x z, f (x+v 1 z) = f x) ->
  exists M : R, 0 < M /\ forall x, f x <= M.
Proof.
move=> cf per.
pose K := @aer_contact_cube R n 1.
have nk : K !=set0.
  exists 0; move=> i; by rewrite ffunE lexx ler01.
have [a [ha bound]] := @continuous_compact_maximum R X K f nk
  (@aer_contact_cube_compact R n 1) cf.
exists (1+`|f a|); split; first by have := normr_ge0 (f a); lra.
move=> x.
have red := @aer_contact_cell_sub R n 1 _
  (@aer_contact_reduction R n 1 ltr01 x).
have le := bound _ red.
rewrite /aer_contact_reduce -aer_contact_lattice_negate per in le.
have := ler_norm (f a); lra.
Qed.

(** Source for [aer_localisation_rescale]: blueprint ct:localization.
    Divide the displacement and the period by the same number. *)
Lemma aer_localisation_rescale l (x : X) (z : lattice) :
  0 < l -> l^-1 *: (x+v l z) = l^-1 *: x + v 1 z.
Proof.
move=> lp; rewrite scalerDr; congr (_ + _).
apply/ffunP=> i; rewrite /v !ffunE.
change (l^-1 * ((z i)%:~R * l) = (z i)%:~R * 1).
by field; rewrite (gt_eqF lp).
Qed.

(** Source for [aer_localisation_weight]: blueprint ct:localization.
    The oscillation of the weight is bounded using any lattice
    translate of the displacement. *)
Lemma aer_localisation_weight (l r : R) (w : X -> R) :
  (forall x, 0 <= w x <= 1) ->
  (forall x z, w (x+v l z) = w x) ->
  (forall x y, `|w y-w x| <= mdist x y / r) ->
  forall x y, `|w y-w x| <= 1 /\
    forall z, `|w y-w x| <= d (x-y+v l z)/r.
Proof.
move=> range per lip x y; split.
- have /andP[xp x1] := range x; have /andP[yp y1] := range y.
  by rewrite ler_norml; apply/andP; split; lra.
move=> z.
have := lip (x+v l z) y.
by rewrite per !inner_metric_distanceE sub0r inner_normN addrAC.
Qed.
End LocalisationWeight.
