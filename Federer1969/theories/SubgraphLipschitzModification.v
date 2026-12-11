(** Federer (1969), 4.5.9, proof of (1), p. 486: localisation of the
    computation of S for a locally Lipschitzian f.  For r > 0 the map
    f~ = f o pi_r, where pi_r is the 1-Lipschitzian radial retraction of
    R^n onto the closed ball B(0, r), is Lipschitzian on all of R^n
    (f is Lipschitzian on the compact ball, 2.2.7, p. 64) and agrees
    with f on B(0, r).  This is the supplied localisation step A of the
    plan in PROGRESS.md (Handoff of agent F43). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric LipschitzUP MetricClosedBalls EuclideanNormClosedBalls
  NormLocalLipschitzCompact BoundaryRectifiabilityRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLipschitzModification.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation pi := (@centred_ball_retraction R n 0 r).

(** Source for [subgraph_lipschitz_modification]: f~ = f o pi_r, with
    pi_r the radial retraction onto B(0, r); the localisation of the
    computation "S = g_# E^n" in Federer 4.5.9, proof of (1), p. 486, to
    test forms supported in U(0, r).  Definition (supplied proof
    detail). *)
Definition subgraph_lipschitz_modification (x : Z) : R := f (pi x).

(** Source for [subgraph_lipschitz_modification_agree]: f~ = f on
    B(0, r), Federer 4.5.9, proof of (1), p. 486.  Supporting lemma
    (supplied proof detail). *)
Lemma subgraph_lipschitz_modification_agree x :
  NZ x <= r -> subgraph_lipschitz_modification x = f x.
Proof.
move=> hx; rewrite /subgraph_lipschitz_modification.
by rewrite centred_ball_retraction_inner // subr0.
Qed.

(** Source for [subgraph_lipschitz_modification_lipschitz]: f~ is
    Lipschitzian on R^n, since f is Lipschitzian on the compact ball
    B(0, r) (2.2.7, p. 64) and Lip pi_r <= 1; Federer 4.5.9, proof of
    (1), p. 486.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_lipschitz_modification_lipschitz :
  exists L, 0 <= L /\ forall y z,
    `|subgraph_lipschitz_modification y - subgraph_lipschitz_modification z|
      <= L * NZ (y - z).
Proof.
have hK := @euclidean_norm_closed_ball_compact R n 0 r.
have [M [_ [hM0 hfM]]] := norm_local_lipschitz_compact hLip hK.
exists M; split => // y z.
have hball w : metric_closed_ball (0 : real_norm_metric_space hNZ) r (pi w).
  rewrite /metric_closed_ball /= real_norm_metric_distanceE.
  rewrite (real_seminorm_subtract hNZ.1).
  by have := centred_ball_retraction_ball 0 hr w; rewrite subr0.
have := hfM (pi y) (pi z) (hball y) (hball z).
rewrite !real_norm_metric_distanceE /subgraph_lipschitz_modification => hle.
have hpi : NZ (pi y - pi z) <= NZ (y - z).
  have [_ hb] := @centred_ball_retraction_lipschitz_bound R n 0 r hr.
  by have := hb y z Logic.I Logic.I; rewrite !real_norm_metric_distanceE mul1r.
exact: le_trans hle (ler_wpM2l hM0 hpi).
Qed.
End SubgraphLipschitzModification.
