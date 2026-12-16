(** OpenAI (2026), Lemma 4.1. Integrate the translated kernel
    and its finite potential against a signed functional on
    a compact space of representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Convolution.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).
Local Notation P := (@aer_contact_potential R X).
Variable Z : topologicalType.
Variable j : Z -> X.
Variable A : (Z -> R) -> R.
Variable b : R.

(** Source for [aer_contact_convolution]: blueprint ct:new-projection.
    The map j associates a point of space to each representative. *)
Definition aer_contact_convolution (k : X * line -> line) (y : X * line) :
    line := A (fun z => k (y.1 - j z,y.2)).
Local Notation H := aer_contact_convolution.

Hypothesis cj : continuous j.
Hypothesis cz : compact (@setT Z).
Hypothesis act : @aer_contact_action R Z setT A b.

(** Source for [aer_contact_shift]: blueprint ct:new-periodised.
    Translations depend continuously on the representative,
    the spatial variable and the scale. *)
Lemma aer_contact_shift (W : topologicalType) (k : X * line -> line)
    (x : W -> X) (s : W -> line) :
    continuous k -> continuous x -> continuous s ->
    continuous (fun p : Z * W => k (x p.2 - j p.1,s p.2)).
Proof.
move=> ck cx cs.
apply: (@aer_contact_pair X line line (Z * W)%type k
  (fun p => x p.2 - j p.1) (fun p => s p.2) ck).
- move=> p; apply: (@continuousB R X (Z * W)%type
    (fun p => x p.2) (fun p => j p.1) p).
  + exact (@continuous_comp _ _ _ snd x p
      (@second_projection_continuous Z W p) (cx p.2)).
  + exact (@continuous_comp _ _ _ fst j p
      (@first_projection_continuous Z W p) (@cj p.1)).
- move=> p; exact (@continuous_comp _ _ _ snd s p
    (@second_projection_continuous Z W p) (cs p.2)).
Qed.

(** Source for [aer_contact_translate]: blueprint ct:new-periodised.
    A translate at a fixed point is an admissible test. *)
Lemma aer_contact_translate (k : X * line -> line) (x : X) (s : R) :
    continuous k -> continuous (fun z => k (x - j z,s)).
Proof.
move=> ck.
exact (@aer_contact_fibre R Z (X * line)%type _
  (x,s) (@aer_contact_shift (X * line)%type k fst snd ck
    (@first_projection_continuous X line) (@second_projection_continuous X line))).
Qed.

(** Source for [aer_contact_convolution_continuous]: blueprint ct:new-periodised.
    Integration gives a jointly continuous convolution. *)
Theorem aer_contact_convolution_continuous (k : X * line -> line) :
    continuous k -> continuous (H k).
Proof.
move=> ck.
exact (@aer_contact_action_continuous R Z _ _ _ act (X * line)%type _
  cz (@aer_contact_shift (X * line)%type k fst snd ck
    (@first_projection_continuous X line) (@second_projection_continuous X line))).
Qed.

(** Source for [aer_contact_convolution_time]: blueprint ct:contact.
    The time derivative of the convolution with the potential
    is minus the scale times the convolution with the kernel. *)
Theorem aer_contact_convolution_time (k : X * line -> line)
    (T : R) (x : X) (s : R) :
    continuous k -> 0 <= T -> 0 < s ->
    der (fun t => H (P k T) (x,t)) s (-(s * H k (x,s))).
Proof.
move=> ck tp sp.
pose f (p : Z * line) := P k T (x - j p.1,p.2).
pose g (p : Z * line) : line := -p.2 * k (x - j p.1,p.2).
have ci : continuous (fun v : line => v) by move=> v; exact: cvg_id.
have cc : continuous (fun _ : line => x) := @cst_continuous line X x.
have cf : continuous f := @aer_contact_shift line (P k T) _ _
  (@aer_contact_potential_continuous R X k ck T tp) cc ci.
have cg : continuous g.
  have ch := @aer_contact_shift line k _ _ ck cc ci.
  move=> p; apply: (@continuousM R (Z * line)%type
    (fun p => -p.2) (fun p => k (x - j p.1,p.2)) p); last exact: ch.
  exact (@continuousN R R^o (Z * line)%type snd p
    (@second_projection_continuous Z line p)).
have df z u : setT z -> `|u-s| < s ->
    der (fun t => f (z,t)) u (g (z,u)).
  move=> _; rewrite ltr_norml=> /andP[lo _].
  rewrite /g /= mulNr.
  exact: (@aer_contact_potential_time R X k ck T (x - j z) u
    (ltac:(by lra))).
have d := @aer_contact_action_derivative R Z _ _ _ act f g s s cz cf cg sp df.
have eq : A (fun z => g (z,s)) = -(s * H k (x,s)).
  rewrite /g /= (@aer_contact_action_scale R Z _ _ _ act (-s) _
    (@aer_contact_translate k x s ck)) mulNr; by [].
by rewrite eq in d.
Qed.

(** Source for [aer_contact_convolution_space]: blueprint ct:contact.
    Spatial differentiation commutes with convolution. *)
Theorem aer_contact_convolution_space (k p : X * line -> line)
    (i : 'I_n) (x : X) (s t : R) :
    continuous k -> continuous p ->
    (forall y h, der (fun v => k (y + v *: e i,s)) h (p (y + h *: e i,s))) ->
    der (fun h => H k (x + h *: e i,s)) t (H p (x + t *: e i,s)).
Proof.
move=> ck cp diff.
pose g (l : X * line -> line) (z : Z * line) :=
  l (x + z.2 *: e i - j z.1,s).
have cg l : continuous l -> continuous (g l).
  move=> cl; exact (@aer_contact_shift line l (fun t => x + t *: e i)
    (fun _ => s) cl (@euclidean_coordinate_line_continuous R n i x)
    (@cst_continuous line line s)).
apply: (@aer_contact_action_derivative R Z _ _ _ act (g k) (g p)
  t 1 cz (cg k ck) (cg p cp) ltr01).
move=> z h _ _.
have eq : (fun v => g k (z,v)) = (fun v => k (x - j z + v *: e i,s)).
  by apply: funext=> v; rewrite /g /= addrAC.
by rewrite eq /g /= addrAC; exact: diff.
Qed.

(** Source for [aer_contact_convolution_laplacian]: blueprint ct:contact.
    The spatial Laplacian is the difference of the convolutions
    at the two endpoint scales. *)
Theorem aer_contact_convolution_laplacian a k p q (T s : R) (x : X) :
    @aer_contact_heat R n a k p q -> 0 < s -> a <= s -> s <= T ->
    \sum_i H (P (q i) T) (x,s) = H k (x,T) - H k (x,s).
Proof.
move=> heat sp as' st.
have tp := ltW (lt_le_trans sp st).
have ck := @aer_contact_heat_continuous R n a k p q heat.
pose g (i : 'I_n) z := P (q i) T (x - j z,s).
have cg i : continuous (g i).
  exact (@aer_contact_translate _ x s (@aer_contact_potential_continuous R X
    (q i) (@aer_contact_heat_second R n a k p q heat i) T tp)).
change (\sum_i A (g i) = H k (x,T) - H k (x,s)).
rewrite -(@aer_contact_action_sum R Z _ _ _ act n g cg).
rewrite /H /= -(@aer_contact_action_sub R Z _ _ _ act _ _
  (@aer_contact_translate k x T ck) (@aer_contact_translate k x s ck)).
congr A; apply: funext=> z.
exact (@aer_contact_potential_laplacian R n a k p q T s (x - j z)
  heat sp as' st).
Qed.
End Convolution.
