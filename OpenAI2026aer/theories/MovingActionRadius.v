(** OpenAI (2026), Lemma 2.10. A test depending on a positive
    radius. No value or regularity at radius zero enters the proof. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  CompactSectionUniform RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus.
From OpenAI2026aer Require Import ContactAction ContactDerivative MovingAction.
From Federer Require Import LocalRealDerivativeAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.


Section MovingActionRadius.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Variable X : topologicalType.
Variable t : R.
Hypothesis tp : 0 < t.
Local Notation domain := (X * line)%type.
Local Notation clamp := (fun u : R => Num.max (t/2) u).
Local Notation up := (fun p : domain => (p.1, (clamp p.2 : line))).
Local Notation cont := (fun h : domain -> line =>
  forall p : domain, 0 < p.2 -> h @ p --> h p).

(** Source for [aer_moving_fibre]: blueprint eq:lt:height-gaussian.
    Restriction of a jointly continuous test to a positive radius. *)
Lemma aer_moving_fibre (f : domain -> line) :
  cont f -> continuous (fun x : X => f (x,t)).
Proof.
move=> cf.
have cv : continuous (fun x : X => (x,(t : line))).
  apply: topological_pair_continuous; last exact: cst_continuous.
  by move=> x; exact: cvg_id.
move=> x; exact (@continuous_comp X domain line
  (fun y => (y,t)) f x (cv x) (@cf (x,t) tp)).
Qed.
(** Source for [aer_moving_clamp]: blueprint eq:lt:height-gaussian.
    Replace radii below half the fixed radius by that lower bound. *)
Lemma aer_moving_clamp (f : domain -> line) :
  cont f -> continuous (fun p => f (up p)).
Proof.
move=> cf.
have cu : continuous up.
  apply: topological_pair_continuous; first exact (@first_projection_continuous X line).
  move=> p; exact (@continuous_max R domain (fun _ => t/2) snd p
    (@cst_continuous domain line (t/2) p) (@second_projection_continuous X line p)).
move=> p.
have pos : 0 < clamp p.2 by rewrite lt_max divr_gt0 ?ltr0n.
exact (@continuous_comp domain domain line up f p (cu p) (@cf (up p) pos)).
Qed.

(** Source for [aer_moving_interval]: blueprint eq:lt:height-gaussian.
    On a neighbourhood of the fixed radius the replacement is
    the identity. *)
Lemma aer_moving_interval (u : R) :
  `|u-t| < t/2 -> t/2 < u /\ clamp u = u.
Proof.
rewrite ltr_norml=> /andP[lo _].
have lt : t/2 < u by lra.
by rewrite (max_r (ltW lt)).
Qed.

Variables (f g : domain -> line).
Hypotheses (cf : cont f) (cg : cont g).
Variable K : set X.
Hypothesis ck : compact K.
Hypothesis df : forall x u, K x -> 0 < u -> D (fun v => f (x,v)) u (g (x,u)).
Variables A B : R -> (X -> R) -> R.
Local Notation one := (fun _ : X => (1 : R)).
Hypotheses (act : forall u, 0 < u -> @aer_contact_action R X K (A u) (A u one))
  (diff : forall v : X -> line, continuous v -> D (fun u => A u v) t (B t v)).

(** Source for [aer_moving_radius]: blueprint eq:lt:height-gaussian,
    the additional integral in the identity for a varying test.
    Here g is the derivative with respect to the radius. *)
Theorem aer_moving_radius :
  D (fun u => A u (fun x => f (x,u))) t
    (B t (fun x => f (x,t)) + A t (fun x => g (x,t))).
Proof.
pose F := fun p : domain => f (up p).
pose G := fun p : domain => g (up p).
have hp : 0 < t/2 by rewrite divr_gt0.
have local x u (hx : K x) (near : `|u-t| < t/2) :
    D (fun v => F (x,v)) u (G (x,u)).
  have [lo eqn] := aer_moving_interval near.
  change (D (fun v => f (x,clamp v)) u (g (x,clamp u))).
  rewrite /= eqn.
  apply: (@real_derivative_neighbourhood_agreement R _ _ u (u-t/2) _
    (ltac:(by rewrite subr_gt0)) _ (@df x u hx (lt_trans hp lo))).
  move=> v; rewrite ltr_norml=> /andP[less _].
  by rewrite max_r //; lra.
have der := @aer_moving_action R X K t F G ck (aer_moving_clamp cf)
  (aer_moving_clamp cg) (t/2) hp local A B tp act diff.
have et := (aer_moving_interval (u:=t) (ltac:(by rewrite subrr normr0))).2.
have ef : (fun x => F (x,t)) = (fun x => f (x,t)).
  by apply: funext=> x; rewrite /F /= et.
have eg : (fun x => G (x,t)) = (fun x => g (x,t)).
  by apply: funext=> x; rewrite /G /= et.
rewrite ef eg in der.
apply: (@real_derivative_neighbourhood_agreement R _ _ t (t/2) _ hp _ der).
by move=> u near; rewrite /F /= (aer_moving_interval near).2.
Qed.
End MovingActionRadius.
