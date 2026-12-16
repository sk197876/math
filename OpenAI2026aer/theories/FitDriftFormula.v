(** OpenAI (2026), Lemma 7.1. Removing the inverse metric from the drift *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring.
From OpenAI2026aer Require Import FitGramFormula FitSecantFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitDriftFormula.
Variables (K : comNzRingType) (m l : nat).
Local Notation slope := 'M[K]_(l,m).
Local Notation base := 'M[K]_m.
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : base).

Local Notation drift := (@aer_fit_drift K m l).


(** Source for [aer_fit_flux_drift]: blueprint ce:fit.
    Before division by the smooth density the drift acts on
    the flux. One factor of the inverse metric is thus
    already included. *)
Definition aer_fit_flux_drift (A : slope) (G H : base) :=
  -(A *m (G *m H)+A *m (G *m H)).
Local Notation Z := aer_fit_flux_drift.

(** Source for [aer_fit_flux_drift_metric]: blueprint ce:fit.
    Applying the missing metric factor gives the signed
    drift in the linearised minimal graph equation. *)
Lemma aer_fit_flux_drift_metric (A : slope) (G H : base) :
  G^T = G -> H^T = H -> Z A G H *m G = -drift A A G G H.
Proof.
move=> sg sh; rewrite /Z /drift mulNmx mulmxDl !trmx_mul sg sh.
by rewrite !mulmxA.
Qed.

(** Source for [aer_fit_flux_drift_pair]: blueprint ce:fit.
    The two terms in the linear correction to the horizontal
    block have the same contraction with the Hessian. *)
Lemma aer_fit_flux_drift_pair (A S : slope) (G H : base) :
  G^T = G -> H^T = H ->
  \tr (H *m (-(G *m A^T *m S+S^T *m A *m G))) = \tr ((Z A G H)^T *m S).
Proof.
move=> sg sh.
have eqn : \tr (H *m (S^T *m A *m G)) = \tr (H *m (G *m A^T *m S)).
  rewrite -[LHS]mxtrace_tr !trmx_mul trmxK sg sh.
  rewrite !mulmxA.
  by rewrite [LHS]mxtrace_mulC !mulmxA.
have neg (X : slope) : (-X)^T = -X^T by apply/matrixP=> i j; rewrite !mxE.
have add (X Y : slope) : (X+Y)^T = X^T+Y^T by apply/matrixP=> i j; rewrite !mxE.
rewrite /Z mulmxN mulmxDr neg add mulNmx mulmxDl.
have trN (X : base) : \tr (-X) = -\tr X by rewrite raddfN.
rewrite !trN !mxtraceD eqn !trmx_mul sg sh.
by rewrite !mulmxA.
Qed.

(** Source for [aer_fit_flux_drift_trace]: blueprint ce:fit.
    Contract the coordinate formula for the displacement
    operator with the matrix of first derivatives. *)
Lemma aer_fit_flux_drift_trace (A U : slope) (G H : base) :
  G^T = G -> H^T = H ->
  (\sum_(h<l) \sum_(i<m) Z A G H h i*(\sum_(j<m) G i j*U h j)) =
    -\tr ((drift A A G G H)^T *m U).
Proof.
move=> sg sh.
have same : -\tr ((drift A A G G H)^T *m U) =
    \tr ((Z A G H *m G)^T *m U).
  have neg (X : slope) : (-X)^T = -X^T by apply/matrixP=> i j; rewrite !mxE.
  by rewrite (aer_fit_flux_drift_metric A sg sh) neg mulNmx raddfN.
rewrite same /mxtrace.
under [in RHS]eq_bigr do rewrite mxE.
rewrite [in RHS]exchange_big; apply: eq_bigr=> h _.
under [in LHS]eq_bigr do rewrite mulr_sumr.
rewrite exchange_big; apply: eq_bigr=> j _.
rewrite !mxE mulr_suml; apply: eq_bigr=> i _.
by rewrite mulrA.
Qed.
End FitDriftFormula.
