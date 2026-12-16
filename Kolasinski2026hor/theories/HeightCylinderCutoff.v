(** MK2, Remark 4.9. Smooth the buffered cylinder ramp with
    a positive kernel. The width can be chosen to keep the
    Lipschitz bound arbitrarily close to the reciprocal radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormMetricContinuity NormClassOneUP
  NormRegularity NormDifferentialUP NormDifferentialLocal NormOpenDomainLaws NormBoundedLinearTopology
  SmoothClassOpenRestriction NormDifferentialLipschitzBound HilbertFormCompactness
  ScalarNormMetricCompleteness SmoothingKernelUP SmoothingKernelSealed
  SmoothingDilationUP SmoothingDilationSealed SmoothingDilationSmooth
  SmoothingDilationNonzeroRadius SmoothingConvolutionUP ContinuousCompactConvolution
  ContinuousSmoothingSmoothness CompactSmoothingSupport SmoothingLipschitzBound
  SmoothingPointwiseOscillation CompactSupportFunctionUP InnerNormTopologyAdapters.
From Allard Require Import AllardGrassmann.
From MK2 Require Import HeightCylinderGeometry HeightCylinderRamp.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylinderCutoff.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation NR := (fun t:R^o=>`|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation E := (inner_metric_space hP).
Local Notation Y := (real_norm_metric_space NX).
Local Notation G := (projection_grassmann R n m).
Local Notation C := (@mk2_closed_cylinder R n m).
Local Notation gauge := (@mk2_cylinder_gauge R n m).

Lemma mk2_height_cylinder_cutoff (q : G) (a : E) (r eps : R) :
  0<r -> 0<eps ->
  let U := interior (C q a (2*r) (2*r)) in
  exists (f : X -> R) (Df : X -> Hom X R^o),
    [ /\ norm_class_all_orders NX hR U f,
      compact (@real_function_support R Y f),
      @real_function_support R Y f `<=` U &
      (forall x, 0<=f x<=1) /\
      (forall x, C q a r r x -> f x = 1) /\
      forall x, U x -> has_norm_differential N NR U f x (Df x) /\
        forall v, `|Df x v|<=(r^-1+eps)*N v ].
Proof.
move=> hr he U.
pose L := r^-1+eps.
have hL : 0<L by rewrite /L addr_gt0 ?invr_gt0.
have hRL : r^-1<L by rewrite /L ltrDl.
have hLR : L^-1<r.
  rewrite invf_plt ?posrE //.
pose d := (r-L^-1)/4.
have hd : 0<d by rewrite /d divr_gt0 ?ltr0n ?subr_gt0.
have hInv : 0<L^-1 by rewrite invr_gt0.
pose w := r-3*d.
have hW : L^-1<w.
  rewrite /w /d.
  have hCoeff : (3:R)/4<1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr_nat.
  have hDiff : 0<r-L^-1 by rewrite subr_gt0.
  have hh : (3/4)*(r-L^-1)<1*(r-L^-1) by rewrite ltr_pM2r.
  rewrite mul1r in hh.
  have hEq : 3*((r-L^-1)/4) = (3/4)*(r-L^-1) by ring.
  by rewrite hEq ltrBrDr addrC -ltrBrDr.
have hw : 0<w := lt_trans hInv hW.
have hLip : w^-1<=L by rewrite invf_ple ?posrE //; exact: ltW.
pose c := 2*r-2*d.
pose u := @mk2_cylinder_ramp R n m q a c w.
have hu := @mk2_cylinder_ramp_continuous R n m q a c w hw.
pose phi := @SmoothingKernel.value R n.
pose hPhi := @SmoothingKernel.laws R n.
pose family := @SmoothingDilation.value R n phi.
pose hFamily := @SmoothingDilation.laws R n phi.
have hSmooth := @smoothing_dilation_smooth R n phi hPhi family hFamily d hd.
have hOff := @smoothing_dilation_zero_beyond_radius R n phi family hPhi hFamily d hd.
have [f hf] := @continuous_compact_convolution_exists R n R^o NR hR
  (@scalar_norm_metric_complete R) u hu (family d) hSmooth d hOff.
have hF := @continuous_smooth_convolution_smooth R n R^o NR hR
    (@scalar_norm_metric_complete R) u hu (family d) d f hSmooth hOff hf.
have hD := (norm_class_firstP NX hR setT f).1 (hF 1%N).
have [Df hDf] := hD.
exists f,Df.
have hInterior x (hx : U x) : norm_domain_interior N U x.
  have hOpen : open (U : set E) := open_interior _.
  have hO := (inner_norm_openP hP U).1 hOpen.
  exact: (norm_domain_interior_neighbourhood NX U x).2 (open_nbhs_nbhs (conj hO hx)).
have hIn := @smooth_class_open_restriction R X R^o N NR NX hR setT U f
  (fun _ _=>I) hInterior hF.
have hRange := @smoothing_scalar_unit_range R n phi hPhi family hFamily d u f hd hf
  (fun x=>@mk2_cylinder_ramp_range R n m q a x c w).
have hBound := @smoothing_lipschitz_bound R n R^o NR hR phi hPhi family hFamily d u f
  (w^-1) hd hf (@mk2_cylinder_ramp_lipschitz R n m q a c w hw).
have hDiff x y : gauge q a x-gauge q a y<=N (x-y).
  exact: le_trans (ler_norm _) (@mk2_cylinder_gauge_lipschitz R n m q a x y).
have hPlateau x (hx : C q a r r x) : f x = 1.
  apply: (@smoothing_pointwise_plateau R n R^o NR hR (@scalar_norm_metric_complete R)
    phi hPhi family hFamily d u f hd hf x 1)=> z hz.
  apply: mk2_cylinder_ramp_plateau hw _.
  have hRadius := @smoothing_dilation_nonzero_radius R n phi family hPhi hFamily d hd z hz.
  have hV := hDiff (x-z) x.
  have heq : x-z-x = -z by rewrite [x-z]addrC addrK.
  rewrite heq inner_normN in hV.
  have hG := (@mk2_cylinder_gauge_le R n m q a x r).1 hx.
  rewrite /c /w.
  lra.
pose K := C q a c c.
pose B := C q a (c+d) (c+d).
have hZero : forall x, ~B x -> f x = 0.
  apply: (@compact_smoothing_support_bound R n R^o NR hR phi hPhi family hFamily
    K B d d u f _ hd (lexx _) _ hf).
  - move=> x z hz hDist.
    apply/(@mk2_cylinder_gauge_le R n m q a x (c+d)).
    have hG := (@mk2_cylinder_gauge_le R n m q a z c).1 hz.
    have hV := hDiff x z.
    lra.
  - move=> x hx.
    apply: mk2_cylinder_ramp_zero hw _.
    case: (leP c (gauge q a x))=> // hLt.
    exfalso; exact: (hx ((@mk2_cylinder_gauge_le R n m q a x c).2 (ltW hLt))).
have hB : @compact Y B := @mk2_closed_cylinder_compact R n m q a (c+d) (c+d).
have hBC := compact_closed (@metric_hausdorff R Y) hB.
have hS := @real_function_support_in_closed_set R Y f B hBC hZero.
have hBIn : B `<=` U.
  have hC : c+d<2*r by rewrite /c; lra.
  move=> x [hx1 hx2].
  exact: mk2_cylinder_strict_interior (le_lt_trans hx1 hC) (le_lt_trans hx2 hC).
split=> //.
- exact: subclosed_compact (@real_function_support_closed R Y f) hB hS.
- exact: subset_trans hS hBIn.
- split; first exact: hRange.
  split; first exact: hPlateau.
  move=> x hx; have hDx := norm_class_one_differential hDf (I : setT x).
  split.
  + exact: (norm_differential_restrict (fun _ _=>I) (hInterior x hx) hDx).
  + move=> v.
    have h := @norm_differential_global_lipschitz_bound R X R^o N NR NX hR f x (Df x)
      (w^-1) hDx hBound v.
    exact: le_trans h (ler_wpM2r (inner_norm_nonnegative hP v) hLip).
Qed.
End HeightCylinderCutoff.
