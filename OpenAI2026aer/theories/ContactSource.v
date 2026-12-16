(** OpenAI (2026), Lemma 4.1. Subtract the projection of
    a probability, multiplied by the mass of the source.
    The signs on the support involve only this difference. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  CompactSectionUniform MeasureSupport RadonSupport TopologicalProductMaps
  CompactSupportUniformBound.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability ContactProbabilityTests
  ContactCluster ContactSelfmax ContactStability ContactAction ContactActionAlgebra
  ContactRadon.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Source.
Variable R : realType.
Variables K Z : metricType R.
Local Notation line := (real_line_metric R).
Local Notation M := (allard_weak_space R K).
Local Notation prob := (@aer_contact_probability R K).
Local Notation valm := (@radon_value R K).
Variable l : K -> Z.
Variable A : (Z -> R) -> R.
Variable m : R.

(** Source for [aer_contact_residual]: blueprint ct:new-projection.
    The projection l sends boundary points to representatives
    in the compact spatial set. *)
Definition aer_contact_residual (mu : M) (f : Z -> R) :=
  A f - m * valm mu (fun z => f (l z)).
Local Notation B := aer_contact_residual.

(** Source for [aer_contact_game]: blueprint ct:new-selfmax.
    The function v accounts for the strict penalty on the
    finite strip. *)
Definition aer_contact_game (f : Z * K -> line) (v : K -> line)
    (p : K * K) : line :=
  A (fun z => f (z,p.2)) - v p.2 - m * f (l p.1,p.2).
Local Notation G := aer_contact_game.

Variable b : R.
Hypothesis ck : compact (@setT K).
Hypothesis cz : compact (@setT Z).
Hypothesis cl : continuous l.
Hypothesis ha : @aer_contact_action R Z setT A b.
Hypothesis mp : 0 < m.
Hypothesis mass : A (fun _ => 1) = m.

(** Source for [aer_contact_probability_action]: blueprint ct:new-projection.
    A probability has functional bound one. *)
Lemma aer_contact_probability_action mu :
    prob mu -> @aer_contact_action R K setT (valm mu) 1.
Proof.
move=> pr; have [hm [hr _]] := pr.
have h := @aer_contact_radon_action R K ck mu hm hr.
by rewrite (@aer_contact_constant R K ck mu 1 pr) in h.
Qed.

(** Source for [aer_contact_residual_action]: blueprint ct:new-projection.
    All probabilities give the same bound for the difference
    functional. *)
Theorem aer_contact_residual_action mu :
    prob mu -> @aer_contact_action R Z setT (B mu) (b + m).
Proof.
move=> pr.
have hl := @aer_contact_action_push R K _ _ _
  (@aer_contact_probability_action mu pr) Z l cl.
have h := @aer_contact_difference_action R Z _ _ _ _ m ha hl (ltW mp).
by rewrite mulr1 in h.
Qed.

(** Source for [aer_contact_residual_mass]: blueprint ct:new-projection.
    The difference annihilates constants. *)
Lemma aer_contact_residual_mass mu :
    prob mu -> B mu (fun _ => 1) = 0.
Proof.
move=> pr; by rewrite /B mass (@aer_contact_constant R K ck mu 1 pr)
  mulr1 subrr.
Qed.

(** Source for [aer_contact_game_continuous]: blueprint ct:new-selfmax.
    The source is fixed while the probability varies. *)
Lemma aer_contact_game_continuous (f : Z * K -> line) (v : K -> line) :
    continuous f -> continuous v -> continuous (G f v).
Proof.
move=> cf cv.
pose h p : line := A (fun z => f (z,p)).
have ch := @aer_contact_action_continuous R Z _ _ _ ha K f cz cf.
have cd : continuous (fun p : K => (h p - v p : line)).
  by move=> p; exact (@continuousB R R^o K h v p (ch p) (cv p)).
have ct : continuous (fun p : K * K => f (l p.1,p.2)).
  move=> p; exact (@continuous_comp (K * K)%type (Z * K)%type line
    (fun p => (l p.1,p.2)) f p
    (@first_factor_map_continuous K Z K l cl p) (cf _)).
move=> p; apply: (@continuousB R R^o (K * K)%type
  (fun p => h p.2 - v p.2) (fun p => m * f (l p.1,p.2)) p).
- exact (@continuous_comp (K * K)%type K line snd (fun p => h p - v p)
    p (@second_projection_continuous K K p) (cd p.2)).
- apply: (@continuousM R (K * K)%type (fun _ => m)
    (fun p => f (l p.1,p.2)) p); last exact: ct.
  exact: cvg_cst.
Qed.

(** Source for [aer_contact_game_value]: blueprint ct:new-selfmax.
    Averaging the payoff gives the action of the residual
    functional, less the penalty. *)
Lemma aer_contact_game_value (f : Z * K -> line) (v : K -> line) mu p :
    continuous f -> prob mu ->
    valm mu (fun z => G f v (z,p)) = B mu (fun z => f (z,p)) - v p.
Proof.
move=> cf pr; have hm := @aer_contact_probability_action mu pr.
pose c := A (fun z => f (z,p)) - v p.
pose g z := f (l z,p).
have cc : continuous (fun _ : K => (c : line)) := @cst_continuous K line c.
have cg : continuous g.
  have h := @aer_contact_fibre R Z K f p cf.
  move=> z; exact (@continuous_comp K Z line l (fun z => f (z,p)) z
    (@cl z) (h (l z))).
have cm : continuous (fun z => (m * g z : line)).
  move=> z; apply: (@continuousM R K (fun _ => m) g z); last exact: cg.
  exact: cvg_cst.
change (valm mu (fun z => c - m * g z) =
  A (fun z => f (z,p)) - m * valm mu g - v p).
rewrite (@aer_contact_action_sub R K _ _ _ hm _ _ cc cm)
  (@aer_contact_action_scale R K _ _ _ hm m g cg)
  (@aer_contact_constant R K ck mu c pr).
by rewrite /c addrAC.
Qed.

(** Source for [aer_contact_source_selfmax]: blueprint ct:new-selfmax.
    The probability is concentrated on maximisers for its own
    residual functional. *)
Theorem aer_contact_source_selfmax (f : Z * K -> line) (v : K -> line) :
    (@setT K) !=set0 -> continuous f -> continuous v ->
    exists mu, prob mu /\ forall p, measure_support mu p ->
      forall q, B mu (fun z => f (z,q)) - v q <= B mu (fun z => f (z,p)) - v p.
Proof.
move=> ne cf cv.
have [mu [pr best]] := @aer_contact_selfmax R K ck (G f v)
  (@aer_contact_game_continuous f v cf cv) ne.
exists mu; split=> // p hp q.
rewrite -(@aer_contact_game_value f v mu p cf pr)
  -(@aer_contact_game_value f v mu q cf pr).
exact (best p hp q).
Qed.

(** Source for [aer_contact_source_stability]: blueprint ct:contact.
    The same argument applies to the increments of a potential,
    where no penalty occurs in the limiting inequalities. *)
Theorem aer_contact_source_stability (f : R -> Z * K -> line) :
    (forall r, continuous (f r)) ->
    (forall C e : R, 0 <= C -> 0 < e ->
      exists mu, prob mu /\ forall p, measure_support mu p ->
        forall r, 0 <= r <= C -> -e <= B mu (fun z => f r (z,p))) ->
    exists mu, prob mu /\ forall p, measure_support mu p ->
      forall r, 0 <= r -> 0 <= B mu (fun z => f r (z,p)).
Proof.
move=> cf approx.
pose v (_ : K) : line := 0.
have cg r := @aer_contact_game_continuous (f r) v (cf r)
  (@cst_continuous K line 0).
have eq mu p r : prob mu ->
    valm mu (fun z => G (f r) v (z,p)) = B mu (fun z => f r (z,p)).
  by move=> pr; rewrite (@aer_contact_game_value (f r) v mu p (cf r) pr)
    /v subr0.
have case' C e : 0 <= C -> 0 < e -> exists mu, prob mu /\
    forall p, measure_support mu p -> forall r, 0 <= r <= C ->
      -e <= valm mu (fun z => G (f r) v (z,p)).
  move=> cp ep; have [mu [pr good]] := approx C e cp ep.
  exists mu; split=> // p hp r hr; by rewrite (eq mu p r pr); exact (good p hp r hr).
have [mu [pr good]] := @aer_contact_stability R K ck
  (fun r => G (f r) v) cg case'.
exists mu; split=> // p hp r rp.
by rewrite -(eq mu p r pr); exact (good p hp r rp).
Qed.
End Source.
