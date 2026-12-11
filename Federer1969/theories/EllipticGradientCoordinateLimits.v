(** Federer (1969), 5.2.6, p. 541. The convergence
    of the coordinate partials gives convergence of
    the actual matrix differential in its Hilbert norm. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts FieldCoordinateFunctional InnerNorm InnerMetric RealMetricBackground EllipticCoordinateVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticGradientCoordinateLimits.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation HH := (inner_metric_space hH).
Local Notation S := (real_line_metric R).
Local Notation N := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).

(** Source for [elliptic_matrix_coordinate_norm_bound]:
    the finite matrix bound in Federer 5.2.6, p. 541,
    uses the inner product of 1.7.9, p. 35. *)
Lemma elliptic_matrix_coordinate_norm_bound (D : H) (a : R) :
  0 <= a -> (forall i j, `|D (e i) j| <= a) ->
  N D <= Num.sqrt ((m*k)%N%:R : R)*a.
Proof.
move=> ha hD.
have hQ := mulr_ge0 (sqrtr_ge0 ((m*k)%N%:R : R)) ha.
rewrite -(ler_sqr (inner_norm_nonnegative hH D) hQ)
  exprMn (sqr_sqrtr (ler0n R (m*k)%N))
  (@elliptic_euclidean_gradient_square R m k D).
have hSum : (\sum_(i < m) \sum_(j < k) (D (e i) j)^+2) <=
    \sum_(i < m) \sum_(j < k) a^+2.
  apply: ler_sum=> i _; apply: ler_sum=> j _.
  have hAbs : `|D (e i) j|^+2 = (D (e i) j)^+2.
    by rewrite -normrX (ger0_norm (sqr_ge0 _)).
  rewrite -hAbs (ler_sqr (normr_ge0 _) ha).
  exact: hD.
have hConst : (\sum_(i < m) \sum_(j < k) a^+2) = ((m*k)%N%:R : R)*a^+2.
  by rewrite !sumr_const !card_ord mulr_natl mulrnA mulrnAC.
by rewrite hConst in hSum.
Qed.

(** Source for [elliptic_matrix_coordinate_limit]:
    the final convergence in Federer 5.2.6, p. 541.
    One eventually common index works for the finitely
    many coordinates of the gradient. *)
Theorem elliptic_matrix_coordinate_limit (D : nat -> HH) (A : HH) :
  (forall i j, (fun n => (D n (e i) j : S)) @ \oo --> (A (e i) j : S)) ->
  D @ \oo --> A.
Proof.
move=> hConvergence V hV.
have [d hd hNear] := proj1 (metricType_numDomainType.nbhs_mdistP A V) hV.
pose C := Num.sqrt ((m*k)%N%:R : R).
have hC : 0 <= C := sqrtr_ge0 _.
pose a := d/(C+1).
have hDen : 0 < C+1 by lra.
have ha : 0 < a by rewrite /a divr_gt0.
have hChoose (ij : ('I_m*'I_k)%type) : exists N,
    forall n, (N<=n)%N -> `|D n (e ij.1) ij.2-A (e ij.1) ij.2| < a.
  have hNb := @nbhsx_ballx R S (A (e ij.1) ij.2 : S) a ha.
  rewrite -(@metricType_numDomainType.ball_mdistE R S) in hNb.
  have [N _ hN] := hConvergence ij.1 ij.2 _ hNb.
  exists N=> n hn.
  have h : mdist (A (e ij.1) ij.2 : S) (D n (e ij.1) ij.2 : S)<a := hN n hn.
  by move: h; rewrite metric_sym real_line_metric_distanceE.
have [n0 hn0] := choice hChoose.
pose N0 := \max_(ij : ('I_m*'I_k)%type) n0 ij.
exists N0=> // n hn.
apply: hNear.
change (is_true (mdist A (D n) < d)).
rewrite metric_sym inner_metric_distanceE.
apply: le_lt_trans (@elliptic_matrix_coordinate_norm_bound (D n-A) a (ltW ha) _) _.
- move=> i j.
  have hSub := linearB (hom_as_linear (@field_coordinate_functional R k j))
    (D n (e i)) (A (e i)).
  rewrite !hom_as_linearE in hSub.
  change ((D n (e i)-A (e i)) j = D n (e i) j-A (e i) j) in hSub.
  rewrite -[(-A)%R]scaleN1r hom_addE hom_scaleE scaleN1r hSub.
  have h := hn0 (i,j) n (leq_trans (leq_bigmax (i,j)) hn).
  exact: ltW h.
- have hC1 : C < C+1 by rewrite ltrDl.
  have hRight : (C+1)*a = d by rewrite /a mulrC divfK ?gt_eqF.
  by rewrite -hRight ltr_pM2r.
Qed.
End EllipticGradientCoordinateLimits.
