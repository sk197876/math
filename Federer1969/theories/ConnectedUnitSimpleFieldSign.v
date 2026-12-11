(** Federer (1969), 4.1.31, pp.389–390:
    two continuous unit simple fields with
    the same associated plane differ by
    one constant sign on a connected
    parameter space. This is the common
    sign-selection step for the original local chart. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import ModuleQuotient SubspaceCarrier Hom RealNormUP NormMetric
  NormMetricContinuity NormMetricSubtractContinuity MetricProductBackground TopologicalProductMaps
  ExteriorGrading AssociatedSubspace SimpleVectors NormedProportionalDirection
  RealMetricBackground ConnectedTwoValuedRealFunction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [connected_unit_simple_field_sign]: the
    original pointwise two-sign comparison has
    one sign on the whole connected
    parameter space, including an empty space.
    See Federer 4.1.31, pp. 389–390. *)
Theorem connected_unit_simple_field_sign (R : realType) (h2 : (1+1:R)!=0)
    (X : lmodType R) m (N : exterior_power X m->R) (hN : is_real_norm N)
    (A : topologicalType)
    (f g : A->real_norm_metric_space hN)
    (hF : continuous f) (hG : continuous g)
    (hFUnit : forall a,N (f a)= 1) (hGUnit : forall a,N (g a)= 1)
    (hSimple : forall a,simple (f a))
    (hPlane : forall a v,FedererSimple.T (g a) v <-> FedererSimple.T (f a) v)
    (hConnected : connected (@setT A)) :
  exists s : R,(s= 1 \/ s= -1) /\ forall a,g a=s*:f a.
Proof.
pose VT := real_norm_metric_space hN.
have hSigns a : g a=f a \/ g a= -f a.
  have hFN : f a!=0.
    by rewrite -(@real_norm_positive R (exterior_power X m) N hN.1 hN.2 (f a)) hFUnit.
  have hGN : g a!=0.
    by rewrite -(@real_norm_positive R (exterior_power X m) N hN.1 hN.2 (g a)) hGUnit.
  have [s [hs hValue]] := @simple_common_plane_signed_direction R h2 X m N hN
    (g a) (f a) hGN hFN (hSimple a) (hPlane a).
  rewrite hGUnit hFUnit mulr1 invr1 scale1r in hValue.
  case: hs=> hSign.
  - left; by rewrite hValue hSign scale1r.
  - right; by rewrite hValue hSign scaleN1r.
pose d (a : A) : real_line_metric R := N (g a-f a).
pose Pair := metric_product VT VT.
pose pair (a : A) : Pair := (g a,f a).
have hPair : continuous pair := topological_pair_continuous hG hF.
have hDifference : continuous (fun a : A => (g a-f a : VT)).
  move=> a; exact: (@continuous_comp A Pair VT pair (fun p : Pair=>p.1-p.2) a
    (hPair a) (@real_norm_metric_subtract_continuous R (exterior_power X m) N hN (pair a))).
have hDistance : continuous d.
  move=> a; exact: (@continuous_comp A VT (real_line_metric R)
    (fun a=>g a-f a) (fun v : VT=>N v) a (hDifference a)
    (@real_norm_metric_norm_continuous R (exterior_power X m) N hN _)).
have hZero a (hSame : g a=f a) : d a=0.
  rewrite /d hSame subrr; exact: real_seminorm_zero hN.1.
have hTwo a (hOpposite : g a= -f a) : d a= 2.
  have hValue : g a-f a=(-2)*:f a.
    by rewrite hOpposite scaleNr scaler_nat mulr2n opprD.
  rewrite /d hValue (real_seminorm_scale hN.1) hFUnit mulr1.
  by rewrite normrN ger0_norm // ler0n.
have hRange a : d a=0 \/ d a= 2.
  have [hSame|hOpposite] := hSigns a.
  - left; exact: hZero hSame.
  - right; exact: hTwo hOpposite.
have hDifferent : (0:R)!=2 by rewrite eq_sym pnatr_eq0.
have hConstant := @connected_two_valued_real_function R A d 0 2
  hDifferent hDistance hRange hConnected.
case: (pselect (exists a : A,True))=> [[a _]|hEmpty].
- have [hSame|hOpposite] := hSigns a.
  + exists 1; split; first by left.
    move=> b; rewrite scale1r.
    have hNorm : N (g b-f b)=0 := eq_trans (hConstant a b) (@hZero a hSame).
    exact: (subr0_eq (hN.2 _ hNorm)).
  + exists (-1); split; first by right.
    move=> b; rewrite scaleN1r.
    have [hSameB|hOppositeB] := hSigns b; last exact: hOppositeB.
    have hImpossible : (0:R)= 2 := eq_trans (esym (@hZero b hSameB))
      (eq_trans (hConstant a b) (@hTwo a hOpposite)).
    by move: hImpossible=> /eqP; rewrite (negbTE hDifferent).
- exists 1; split; first by left.
  move=> a; exfalso; apply: hEmpty; by exists a.
Qed.
