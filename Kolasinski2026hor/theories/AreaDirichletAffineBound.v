(** MK2, Lemma 7.6. Combine the original-ball affine comparison with
    Hölder's inequality and the Dirichlet gradient estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureAlmostUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  RealPower.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From MK2 Require Import AreaOuterAffinePoincare AreaFiniteMassNorms AreaHessianRadiusScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineBound.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation T := (inner_metric_space hX).
Local Notation B s := [set x : T | NX (x-(0:T)) < s].
Local Notation hB s := (@gt_ball_norm_domain_interior R m (0:T) s).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu s := (measure_restrict Leb (B s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (B s)).
Local Notation L s p := (total_scalar_lp (mu s) p%:E).
Local Notation N s p := (finite_total_scalar_lp_norm (mu s) p%:E).
Local Notation J := [the finType of (('I_m * 'I_k) * 'I_m)%type].
Local Notation e := (@coordinate_basis R m).
Local Notation d2 w := (fun x : T => \sum_(j : J) `|w j.1.1 j.1.2 j.2 x|).
Local Notation Grad F := (fun x : T => NH (F x)).
Local Notation Err u a b := (fun x : T => NY (u x-(b x+a))).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation C := ((2:R)^+m * (2 * m%:R * k%:R)).

Theorem mk2_7_6_dirichlet_half_ball_hessian_bound (r Gamma p : R)
    (u : X -> Y) (F Fg : X -> H) :
  (0 < m)%N -> 0 < r -> 0 <= Gamma ->
  (forall j, L r (2:R) (fun x => u x j)) ->
  (forall i j, L r (2:R) (fun x => F x (e i) j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex i)
      (fun x => u x j) (fun x => F x (e i) j)) ->
  L r (2:R) (Grad F) -> L r (2:R) (Grad Fg) ->
  N r (2:R) (Grad F) <= 4*N r (2:R) (Grad Fg) ->
  (forall (a : Y) (b : H), exists w : 'I_m -> 'I_k -> 'I_m -> X -> R,
    (forall i j l, L (r/2) p (w i j l) /\
      has_weak_derivative (hB (r/2)) (gt_one_coordinate_multiindex l)
        (fun x => F x (e i) j) (w i j l)) /\
    N (r/2) p (d2 w) <= Gamma*real_power r (-2-m%:R+1/2)*N r (1:R) (Err u a b)) ->
  exists w : 'I_m -> 'I_k -> 'I_m -> X -> R,
    (forall i j l, L (r/2) p (w i j l) /\
      has_weak_derivative (hB (r/2)) (gt_one_coordinate_multiindex l)
        (fun x => F x (e i) j) (w i j l)) /\
    N (r/2) p (d2 w) <= (Gamma*C*(4*Num.sqrt omega))*
      real_power r (-1/2-m%:R/2)*N r (2:R) (Grad Fg).
Proof.
move=> hm0 hr hGamma hu hF hL hG hComp hMen.
have ho : 0 < omega := (euclidean_unit_ball_volumeE R m).2.
pose mass := omega*r^+m.
have hMass : 0 < mass by rewrite /mass mulr_gt0 ?exprn_gt0.
have hTot : mu r setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eB : B r=[set x : T | `|x-(0:T)| < r] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite eB euclidean_ball_measure.
have [a [b [_ [_ [_ [_ hP]]]]]] := @mk2_7_6_outer_affine_poincare_lone R m k r u F hm0 hr hu hF.
have [w [hW hLen]] := hMen a b.
exists w; split; first exact hW.
have [_ [hH _]] := @mk2_7_6_finite_mass_l1_l2 R T (mu r) (hm r) mass hMass hTot _ hL.
have hS : Num.sqrt mass = Num.sqrt omega*real_power r (m%:R/2).
  exact: (@mk2_7_6_ball_sqrt_scaling R r omega m hr ho).
have hC : 0 <= C by rewrite !mulr_ge0 ?exprn_ge0 ?ler0n.
have h4 : 0 <= 4*Num.sqrt omega by rewrite mulr_ge0 ?ler0n ?sqrtr_ge0.
have hL1 : N r (1:R) (Err u a b) <=
    C*r*((4*Num.sqrt omega)*real_power r (m%:R/2)*N r (2:R) (Grad Fg)).
  apply: le_trans hP _.
  have he : (4*Num.sqrt omega)*real_power r (m%:R/2)*N r (2:R) (Grad Fg) =
      Num.sqrt mass*(4*N r (2:R) (Grad Fg)) by rewrite hS; ring.
  have hB := le_trans hH (ler_wpM2l (sqrtr_ge0 _) hComp).
  rewrite he.
  exact (ler_wpM2l (mulr_ge0 hC (ltW hr)) hB).
exact (@mk2_7_6_menne_radius_scaling R r Gamma C (4*Num.sqrt omega)
  (N r (1:R) (Err u a b)) (N r (2:R) (Grad Fg)) (N (r/2) p (d2 w))
  m hr hGamma hC h4 hLen hL1).
Qed.
End DirichletAffineBound.
