(** MK2, Corollary 3.15. Restriction to a nondegenerate compact
    subinterval preserves both actual derivatives of the geodesic. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassZeroTopology RelativeClassUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness.
From MK2 Require Import BendingCurves CompactCurveDerivatives BendingParameterChange
  RelativeIntervalCurve.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GeodesicCompactRestriction.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hNX).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation DI := (@mk2_real_interval_derivative R E N hN).
Local Notation rel := (@norm_class_relative R X E NX N hNX hN).

Lemma mk2_real_interval_compact_restriction (I : set X) (f : X -> E) (a b : R) :
  mk2_nondegenerate_real_interval I -> rel I I f 2%N -> a < b -> I a -> I b ->
  rel `[a,b] `[a,b] f 2%N /\ forall t, (`[a,b] : set X) t ->
  D a b f t = DI I f t /\ D a b (D a b f) t = DI I (DI I f) t.
Proof.
move=> hI hf hab ha hb.
have hSub := hI.2 a b ha hb.
split.
- move=> t ht.
  have [U [G [htU [hG hEq]]]] := hf t (hSub t ht).
  exists U,G; split=> //; split=> // z hz hzU.
  by split=> //; exact: (hEq z (hSub z hz) hzU).2.
move=> t ht.
have [U [G [V [W [hU [htU [hMatch hD]]]]]]] :=
  @mk2_real_interval_class_two_derivatives R E N hN I f hI hf t (hSub t ht).
have hV z (hz : (`[a,b] : set X) z) (hzU : U z) : D a b f z = V z :=
  @mk2_interval_derivative_from_ambient R n a b z f G U (V z) hab hz hU
    (fun x hx hxU => (hMatch x (hSub x hx) hxU).1) (hD z hzU).1.
have hW := @mk2_interval_derivative_from_ambient R n a b t (D a b f) V U (W t)
  hab ht hU (fun x hx hxU => esym (hV x hx hxU)) (hD t htU).2.
by rewrite (hV t ht htU) hW (hMatch t (hSub t ht) htU).2.1 (hMatch t (hSub t ht) htU).2.2.
Qed.
End GeodesicCompactRestriction.
