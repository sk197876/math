(** OpenAI (2026), Lemma 4.2. A continuous representative
    on a closed interval of positive scales. *)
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
From OpenAI2026aer Require Import GaussianKernel ContactCell
  ContactAction ContactProbability ContactRadon ContactConvolution LocalisationContact.
From Federer Require Import TopologicalProductMaps SummableRealFunctionUP
  MeasureSubsetIntegral LebesgueScalarMeasure.
From Federer Require Import MeasureUP RadonMeasureUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import CompactMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationConvolution.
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
Variable Y : metricType R.
Variable j : Y -> X.
Hypotheses (cy : compact (@setT Y)) (cj : continuous j).
Variables (A : (Y -> R) -> R) (tau : set Y -> \bar R).
Local Notation B := (@radon_value R Y tau).
Local Notation H := (@aer_contact_convolution R n Y j).
Variable m : R.
Hypotheses (act : @aer_contact_action R Y setT A m)
  (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation int a b f v0 := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v0%:E).

(** Source for [aer_localisation_section]: blueprint
    eq:ct:localized-cumulative. Use only a continuous kernel
    which agrees with the given one above the lower endpoint. *)
Lemma aer_localisation_section (k : X * line -> line) (x : X) :
  continuous k -> continuous (fun t : line => H A k (x,t)).
Proof.
move=> ck.
have cv : continuous (fun t : line => (x,t)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> t; exact: cvg_id.
have ch := @aer_contact_convolution_continuous R n Y j A m cj cy act k ck.
move=> t; exact (@continuous_comp line (X * line)%type line (fun u => (x,u))
  (H A k) t (cv t) (ch (x,t))).
Qed.

(** Source for [aer_localisation_convolution]: blueprint
    eq:ct:localized-cumulative. Here the spatial projection of
    the contact measure enters through its nonnegative convolution h. *)
Theorem aer_localisation_convolution (k g : X * line -> line)
    (x : X) (s rho w e d : R) (f h : R -> R) :
  0 < s -> s <= rho -> 0 <= w -> w <= 1 -> 0 < e -> 0 < d ->
  continuous k -> (forall y t, s <= t -> g (y,t) = k (y,t)) ->
  (forall t, s <= t <= rho -> 0 <= h t /\ 0 <= H B g (x,t)) ->
  (forall t, s <= t <= rho -> f t <= w*H A g (x,t) - (e/2)*(H B g (x,t)+d)) ->
  0 <= f s - h s ->
  (forall u, s <= u <= rho -> exists z, 0 <= z /\
    int s u (fun t => t * (f t - h t)) z) ->
  [ /\ 0 < w, h s + (e/2)*(H B g (x,s)+d) <= H A g (x,s) &
    forall u, s <= u <= rho -> exists z, 0 <= z /\
      int s u (fun t => t * (H A g (x,t) - (e/2)*(H B g (x,t)+d))) z ].
Proof.
move=> sp sr wp w1 ep dp ck same pos high sign area.
have ap := @aer_contact_radon_action R Y cy tau mt rt.
pose G := fun t : line => (H A k (x,t) - (e/2)*(H B k (x,t)+d) : line).
have ca := @aer_localisation_section k x ck.
have cb := @aer_contact_convolution_continuous R n Y j _ _ cj cy ap k ck.
have cv : continuous (fun t : line => (x,t)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> t; exact: cvg_id.
have cg : continuous G.
  move=> t; apply: (@continuousB R R^o line _ _ t (ca t)).
  apply: (@continuousM R line (fun _ => e/2) _ t); first exact: cvg_cst.
  apply: (@continuousD R R^o line _ (fun _ => d) t); last exact: cvg_cst.
  exact (@continuous_comp line (X * line)%type line (fun u => (x,u))
    (H B k) t (cv t) (cb (x,t))).
have vs : 0 < H B g (x,s)+d.
  have := (pos s (ltac:(by rewrite lexx))).2; lra.
apply: (@aer_localisation_contact R s rho w e f h
  (fun t => H A g (x,t)) (fun t => H B g (x,t)+d) G sp sr wp w1 ep vs
  _ high sign area cg).
- move=> t ht; have [hp bp] := pos t ht.
  by split=> //; lra.
move=> t /andP[st _].
have eqn : (fun y => g (x-j y,t)) = (fun y => k (x-j y,t)).
  by apply: funext=> y; apply: same.
by rewrite /G /aer_contact_convolution /= eqn.
Qed.
End LocalisationConvolution.
