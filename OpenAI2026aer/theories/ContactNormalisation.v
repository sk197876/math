(** OpenAI (2026), Lemma 4.1. The periodised Gaussian
    preserves constants on the torus. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology normedtype ring lra.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension PartialFunctionPrecomposition
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureRestriction
  RestrictedIntegralIdentity NonnegativeSubsetIntegralComparison
  SummableRealFunctionUP NonnegativeSum NonnegativeSumSupport
  TotalCountableNonnegativeIntegral MeasurePushforward
  InjectivePushforwardIntegral.
From Federer Require Import RealMetricBackground GrassmannAbbreviations
  InnerNorm InnerMetric InnerNormedTopology EuclideanInnerProduct
  EuclideanAdditiveGroup EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanLebesgueTranslation TopologicalBorel BorelRegularMeasureUP
  BorelFunctionUP BorelFunctionBasic MeasureBasic.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import GaussianKernel ContactCell
  ContactBorel ContactBorelSource ContactTransfer ContactPartition
  ContactGaussian ContactHeatKernel ContactGaussianMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Normalisation.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation G := (@aer_gaussian R V 0).
Local Notation line := (extended_real_line R).
Local Notation J := {ffun 'I_n -> int}.
Variable l : R.
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation C := (@aer_contact_cell R n l).
Local Notation L := (measure_restrict M C).
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation F := (@aer_contact_average R n K).
Hypothesis lp : 0 < l.

(** Source for [aer_contact_cell_volume]: blueprint ct:new-conventions.
    The half-open cell lies between the open and closed
    cubes of the same volume. *)
Lemma aer_contact_cell_volume : L setT = (l^+n)%:E.
Proof.
have pos (i : 'I_n) : (0 : R) <= l := ltW lp.
have lo := @euclidean_open_box R n (fun _ => 0) (fun _ => l) pos.
have hi := @euclidean_closed_box R n (fun _ => 0) (fun _ => l) pos.
rewrite prodr_const card_ord subr0 in lo hi.
rewrite /measure_restrict setIT; apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite -hi; exact (@measure_mono R X M hm _ _ (@aer_contact_cell_sub R n l)).
- rewrite -lo; apply: (@measure_mono R X M hm)=> x hx j.
  have /andP[a b] := hx j; by rewrite (ltW a) b.
Qed.

(** Source for [aer_contact_cell_finite]: blueprint ct:new-conventions.
    Restriction to one cell gives a finite Borel source. *)
Lemma aer_contact_cell_finite : @aer_contact_finite_measure R V L.
Proof.
constructor.
- exact (measure_restrict_is_measure hm C).
- move=> U bu; apply: measure_restrict_measurable.
  exact (@borel_regular_borel_measurable R X M hm
    (@euclidean_lebesgue_borel_regular R n) U bu).
- by rewrite aer_contact_cell_volume ltry.
Qed.

Let A z := [set x : X | C (v z + x)].
Let p z (x : X) := euclidean_translation (- v z) x.

Local Lemma measurable z : measure_measurable M (A z).
Proof.
apply: (@borel_regular_borel_measurable R X M hm
  (@euclidean_lebesgue_borel_regular R n)).
have ct : continuous (fun x : X => (v z + x : X)).
  move=> x; exact (@continuousD R X X (fun _ => v z) id x
    (@cst_continuous X X (v z) x) (@cvg_id X (nbhs x))).
exact (@borel_function_preimage X X _ (@continuous_borel_function X X _ ct)
  C (@aer_contact_cell_borel R n l)).
Qed.

Local Lemma partition x : exists! z, A z x.
Proof.
pose neg (z : J) : J := [ffun j => -z j].
pose index := @aer_contact_index R n l x.
have inv z : neg (neg z) = z by apply/ffunP=> j; rewrite /neg !ffunE opprK.
have mem z : A z x <-> index = neg z.
  rewrite /index -(@aer_contact_cell_index R n l lp x (neg z)).
  by rewrite /neg aer_contact_lattice_negate opprK addrC.
exists (neg index); split; first by rewrite mem inv.
by move=> z hz; rewrite ((mem z).1 hz) inv.
Qed.

Local Lemma tr z : measure_pushforward (p z) L = measure_restrict M (A z).
Proof.
apply: funext=> S.
have eq : p z @^-1` (A z `&` S) = C `&` (p z @^-1` S).
  by apply/seteqP; split=> x; rewrite /A /p /euclidean_translation /= addNKr.
have h := congr1 (fun mu => mu (A z `&` S))
  (@euclidean_lebesgue_translation_pushforward R n (-v z)).
change (M (p z @^-1` (A z `&` S)) = M (A z `&` S)) in h.
rewrite eq in h; exact h.
Qed.

Local Lemma pinj z : injective (p z).
Proof.
move=> x y e; have h := congr1 (fun t => v z + t) e.
by rewrite /p /euclidean_translation /= !addNKr in h.
Qed.

(** Source for [aer_contact_normalisation_integral]: blueprint
    eq:ct:conv:partition. Unfold the lattice sum into an
    integral of the Euclidean Gaussian. *)
Theorem aer_contact_normalisation_integral x s :
    0 < s ->
    is_measure_integral L (real_total_integrand (fun y => K (x-y,s))) 1%:E.
Proof.
move=> sp.
pose f (y : X) : line := (G s n (x-y))%:E.
have pos y : (0 <= f y)%E.
  rewrite /f lee_fin; exact (ltW (@aer_gaussian_positive R V 0 s n sp _)).
have hf : is_measure_integral M (partial_function_total f) 1%:E.
  have h := @aer_contact_translated_mass R n s sp x.
  apply: (@measure_integral_graph_equivalent R X M _ _ _ _ h)=> y t.
  by rewrite real_total_integrand_graph.
have h := @aer_contact_unfold R X [the countType of J] M hm A measurable
  partition f pos L (measure_restrict_is_measure hm C) p pinj tr _ hf.
apply: (@measure_integral_graph_equivalent R X L _ _ _ _ h)=> y t.
rewrite real_total_integrand_graph -(@aer_contact_gaussian_finite R n l _ _ lp sp).
have e : (fun z => f (p z y)) = (fun z => (G s n (x-y+v z))%:E).
  apply: funext=> z.
  by rewrite /f /p /euclidean_translation opprD opprK addrA addrAC.
change (@nonnegative_sum R J setT (fun z => f (p z y)) = t <->
  @aer_contact_gaussian_sum R n l (x-y,s) = t).
by rewrite e.
Qed.

(** Source for [aer_contact_average_one]: blueprint ct:localization.
    The constant density one therefore has convolution one
    at every point and every positive scale. *)
Theorem aer_contact_average_one x s :
    0 < s -> F L (x,s) = 1.
Proof.
move=> sp; exact (radon_valueP (@aer_contact_normalisation_integral x s sp)).
Qed.
End Normalisation.
