(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.7 (def:regular) and 3.8 (mr:regular). A radius ρ is regular if
    0 < ρ < 1 and there is a map v as in the second part of 3.6
    ([hsys_sphere_trace], HsysSphereValues.v); then K_ρ = v[∂U(0, ρ)].
    3.8: K_ρ is compact, and if g ∈ C^1_c(R^{n+1}, R^{n+1}) and
    spt g ∩ K_ρ = ∅, then g(v(x)) = 0 for x ∈ ∂U(0, ρ), hence
    β_ρ(g) = 0, and 3.6 yields 3.8(regular):
    Σ_ρ(Dg) = τ_ρ(g). The set K_ρ is
    attached to the map v ([hsys_K]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric InnerBoundedness
  InnerFiniteCompactness MetricClosedBalls EuclideanClosedSupportTubeNorm
  HomInner EuclideanHomInnerCharts HausdorffMeasure.
From Kolasinski2026 Require Import HsysNotation HsysPushSetting
  HsysPushBounds HsysC1c HsysSphereValues.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Regular.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hX).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).

(** Source for [hsys_regular]: Kolasiński (2026), 3.7 (def:regular):
    ρ is regular if 0 < ρ < 1 and there is a map v as in the second part
    of 3.6. *)
Definition hsys_regular (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (rho : R) : Prop :=
  0 < rho < 1 /\ exists v, hsys_sphere_trace H u Du rho v.

(** Source for [hsys_K]: Kolasiński (2026), 3.7 (def:regular),
    K_ρ = v[∂U(0, ρ)]. *)
Definition hsys_K (v : X -> Z) (rho : R) : set Z := v @` hsys_sphere rho.

(** Source for [hsys_sphere_compact]: Federer 1.7.1, p. 28, and 2.2.9,
    p. 65: the sphere ∂U(0, ρ) of R^n is closed and bounded, hence
    compact. *)
Lemma hsys_sphere_compact (rho : R) : compact (hsys_sphere rho : set T).
Proof.
apply: (inner_finite_basis_boundedly_compact heX).
  have -> : (hsys_sphere rho : set T) =
      [set x : T | NX x <= rho] `&` ~` [set x : T | mdist (0 : T) x < rho].
    apply/seteqP; split=> x /=.
      by rewrite inner_metric_distanceE sub0r inner_normN => ->; split;
        rewrite ?lexx ?ltxx.
    rewrite inner_metric_distanceE sub0r inner_normN => -[hle hlt].
    by apply/eqP; rewrite eq_le hle leNgt; apply/negP.
  apply: closedI; first exact: inner_norm_sublevel_closed.
  exact/open_closedC/metric_open_ball_open.
by exists rho => x ->.
Qed.

Variables (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z) (rho : R)
  (v : X -> Z).
Hypothesis hv : hsys_sphere_trace H u Du rho v.

(** Source for [hsys_K_compact]: Kolasiński (2026), 3.8: K_ρ is compact,
    as the image of the compact sphere ∂U(0, ρ) under the map v, which
    is continuous on it. *)
Lemma hsys_K_compact : compact (hsys_K v rho : set TZ).
Proof.
have [hc _ _ _] := hv.
by have := continuous_compact hc (@hsys_sphere_compact rho).
Qed.

(** Source for [hsys_K_compact_norm]: Kolasiński (2026), 3.8, the same
    assertion in the topology of the norm of R^{n+1} used for supports
    in 2.1 (Federer 2.2.9). *)
Lemma hsys_K_compact_norm : compact (hsys_K v rho : set NTZ).
Proof. exact/(inner_norm_compact_topology_iff hZ)/hsys_K_compact. Qed.

(** Source for [hsys_regular_identity]: Kolasiński (2026), 3.8
    (eq:regular): if g ∈ C^1_c(R^{n+1}, R^{n+1}) and spt g ∩ K_ρ = ∅,
    then g(v(x)) = 0 for x ∈ ∂U(0, ρ), hence β_ρ(g) = 0, and 3.6 yields
    Σ_ρ(Dg) = τ_ρ(g). *)
Lemma hsys_regular_identity (g : Z -> Z) (Dg : Z -> Hom Z Z) :
  hsys_C1c g Dg ->
  closure [set y : NTZ | g y <> 0] `&` hsys_K v rho = set0 ->
  hsys_Sigma_value u Du rho Dg = hsys_tau_value H u Du rho g.
Proof.
move=> hg hK; have [_ _ _ hs] := hv.
rewrite (hs g Dg hg) hsys_beta_vanish ?addr0 // => x hx.
apply: contrapT => hgx.
have : (closure [set y : NTZ | g y <> 0] `&` hsys_K v rho) (v x).
  by split; [exact: subset_closure | exists x].
by rewrite hK.
Qed.

End Regular.
