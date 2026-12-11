(** Giusti (2003), section 10.2, equation (10.25).
    Compress the scalar ramp in the normal coordinate.  Its
    value and its derivative eventually equal those of the
    normal coordinate at every point above the flat face. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology EuclideanCoordinateMetric
  InnerNorm HilbertFormCompactness RealNormUP Hom FiniteCoordinates FieldCoordinateFunctional
  NormDifferentialUP NormDifferentialLinear NormDifferentialChain NormDifferentialLocal
  NormDifferentialArithmetic NormClassOneUP NormRegularity NormRegularityOperations
  NormOpenDomainLaws NormDifferentialDirectional NormClassOneLaws.
From Giusti2003 Require Import BoundaryNormalAffineRamp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScaledNormalRamp.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation p := (@field_coordinate_functional R m ord0).
Local Notation rate j := ((j.+1%:R) : R).

Theorem giusti_10_25_scaled_normal_ramps :
  exists (q : nat -> X -> R^o) (d : nat -> X -> R) (B : R),
    1 <= B /\
    (forall j, norm_class_all_orders GX GS setT (q j)) /\
    (forall j, is_norm_class_one_field NX NS setT (q j) (fun x => d j x*:p)) /\
    (forall j (x : X), x ord0 <= (rate j)^-1 -> q j x = 0) /\
    (forall j (x : X), `|q j x| <= `|x ord0|) /\
    (forall j (x : X), `|d j x| <= B) /\
    (forall (x : X), 0 < x ord0 -> exists J : nat, forall j, (J<=j)%N -> q j x=x ord0 /\ d j x = 1).
Proof.
have [b [D [B [hB [hD [hBC [hb0 [hb1 [hd1 [hb hd]]]]]]]]]] :=
  @giusti_10_25_normal_affine_ramp R.
pose T j : Hom X R^o := (rate j)*:p.
pose q j x := (rate j)^-1 * b (T j x).
pose d j x := D (T j x) 1.
have hj j : 0 < rate j by rewrite ltr0n.
have eT j x : T j x = rate j*x ord0 by rewrite /T hom_scaleE.
have hT j : norm_bounded_linear NX NS (T j).
  exists (rate j); split; first exact: ltW (hj j).
  move=> x; rewrite eT normrM (ger0_norm (ltW (hj j))).
  exact: (@ler_wpM2l R (rate j) (ltW (hj j)) _ _ (@euclidean_coordinate_norm_bound R m ord0 x)).
have hQ j l : norm_class GX GS setT (q j) l.
  have hLinear := @norm_class_linear R X R^o NX NS GX GS setT (T j) l
    (fun x _ => norm_full_domain_interior NX x) (hT j).
  have hC := norm_class_compose_on (fun _ _ => Logic.I) hLinear (hB l).
  change (norm_class GX GS setT (fun x => (rate j)^-1*:b (T j x)) l).
  exact: (@norm_class_scale R X R^o NX NS GX GS setT _ ((rate j)^-1) l hC).
exists q,d,B; split=> //; split; first exact: hQ.
split.
- move=> j.
  have [F hF] := (@norm_class_firstP R X R^o NX NS GX GS setT (q j)).1 (hQ j 1%N).
  have eF : F=(fun x => d j x*:p).
    apply: funext=> x.
    have hx := norm_full_domain_interior NX x.
    have hDT := @norm_differential_linear R X R^o NX NS GX GS setT x (T j) hx (hT j).
    have hDB := @norm_class_one_differential R R^o R^o NS NS setT b D hD (T j x) Logic.I.
    have h := norm_differential_chain GX GS GS hDT hDB.
    have h0 := @norm_differential_restrict R X R^o NX NS _ setT _ x _
      (fun _ _ => conj Logic.I Logic.I) hx h.
    have hScale := norm_differential_scale GX GS ((rate j)^-1) h0.
    have hDq := @norm_class_one_differential R X R^o NX NS setT (q j) F hF x Logic.I.
    rewrite (norm_differential_unique GX GS hDq hScale).
    apply: hom_ext=> v.
    rewrite hom_scaleE hom_compE eT hom_scaleE.
    have eScalar (L : Hom R^o R^o) u : L u = u*L 1.
      have hLin : L (u*:(1:R^o)) = u*:L 1.
        by rewrite -!(hom_as_linearE L) linearZ.
      change (L (u*1)=u*L 1) in hLin.
      by rewrite mulr1 in hLin.
    rewrite eScalar /d /p.
    change ((rate j)^-1*(rate j*v ord0*D (T j x) 1)=D (T j x) 1*v ord0).
    have ek : (rate j)^-1*(rate j*v ord0*D (T j x) 1)=((rate j)^-1*rate j)*(D (T j x) 1*v ord0) by ring.
    by rewrite ek mulVf ?gt_eqF // mul1r.
  by rewrite -eF.
split.
- move=> j x hx; rewrite /q hb0 ?mulr0 // eT.
  have h0 := @ler_wpM2l R (rate j) (ltW (hj j)) _ _ hx.
  by rewrite mulfV ?gt_eqF // in h0.
split.
- move=> j x; rewrite /q normrM.
  have hi : 0 < (rate j)^-1 by rewrite invr_gt0 hj.
  rewrite (ger0_norm (ltW hi)).
  have h0 := @ler_wpM2l R _ (ltW hi) _ _ (hb (T j x)).
  by rewrite eT normrM (ger0_norm (ltW (hj j))) !mulrA mulVf ?gt_eqF // mul1r in h0.
split; first by move=> j x; exact: hd.
move=> x hx.
pose a := 2/(x ord0).
have ha : 0 <= a by rewrite divr_ge0 ?ler0n //; exact: ltW hx.
pose J := Num.bound a.
have hJ : a < J%:R := archi_boundP ha.
exists J=> j hjj.
have hAJ : (J%:R : R) <= rate j by rewrite ler_nat; exact: leq_trans hjj (leqnSn j).
have hL := lt_le_trans hJ hAJ.
have hXT : 2 < T j x by rewrite eT; move: hL; rewrite /a ltr_pdivrMr.
split.
- by rewrite /q hb1 ?ltW // eT mulrA mulVf ?gt_eqF // mul1r.
by rewrite /d hd1 //=; change ((1:R)*1 = 1); rewrite mulr1.
Qed.
End BoundaryScaledNormalRamp.
