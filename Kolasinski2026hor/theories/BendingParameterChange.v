(** MK2, Theorem 3.12. Change the parameter of the original
    class-two curve before applying the half-scale bounds from
    either side of the maximising parameter. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology ring.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormClassZeroTopology NormDifferentialLinear NormDifferentialChain
  NormDifferentialSubtraction NormDifferentialArithmetic NormAffineDilationDifferentials
  NormHigherCurveDerivativeUP NormRegularity NormRegularityOperations NormOpenPreimage
  RelativeClassUP PartialFunctionUP PartialFunctionExtensionSealed GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness.
From MK2 Require Import BendingCurves DerivativeOnSubsets CompactCurveDerivatives CompactCurveExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingParameterChange.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hNX).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation relative := (@norm_class_relative R X E NX N hNX hN).

(** The value selected on the compact interval by Definition 3.4
    is the coefficient of an actual local extension differential. *)
Lemma mk2_interval_derivative_from_ambient (a b t : R) (f g : X -> E) (U : set X) (v : E) :
  a < b -> (`[a,b] : set X) t -> @open RX U ->
  (forall z, (`[a,b] : set X) z -> U z -> g z=f z) ->
  has_norm_differential NX N U g t (scalar_coefficient_linear_map v) -> D a b f t=v.
Proof.
move=> hab ht hU hAgree hD.
have hValue := @mk2_compact_curve_derivative_from_extension R E N hN a b t f g U
  (scalar_coefficient_linear_map v) hab ht hU hAgree hD.
change (partial_function_graph (@mk2_derivative_on_subset R E N hN `[a,b] f) t (1*:v)) in hValue.
rewrite scale1r in hValue.
exact: (@PartialFunctionExtension.laws X E (@mk2_derivative_on_subset R E N hN `[a,b] f) 0 t v hValue).
Qed.

(** The two affine changes of parameter in Theorem 3.12 are
    obtained by using slope one and minus one. Their actual first
    and second derivatives are the pulled-back derivative values. *)
Lemma mk2_bending_affine_parameter_fields (a b p q c alpha : R) (f : X -> E) :
  a < b -> p < q -> relative `[a,b] `[a,b] f 2%N ->
  (forall z, (`[p,q] : set X) z -> (`[a,b] : set X) (alpha*z+c)) ->
  let F := fun z : X => f (alpha*z+c)-f c in
  relative `[p,q] `[p,q] F 2%N /\
  forall z, (`[p,q] : set X) z ->
    D p q F z = alpha*:D a b f (alpha*z+c) /\
    D p q (D p q F) z = (alpha*alpha)*:D a b (D a b f) (alpha*z+c).
Proof.
move=> hab hpq hRel hMap F.
have [U [G [hG [hIU hEq]]]] := @mk2_compact_interval_class_extension R E N hN a b f 2%N hab hRel.
have [V [hV hDG]] := mk2_open_curve_class_derivative hG.
have [W [hW hDV]] := mk2_open_curve_class_derivative hV.
have hOpen := @norm_class_zero_domain_open R X E NX N hNX U G (norm_class_continuous hG).
pose A (x : X) := alpha*:x+c.
pose L : Hom X X := alpha*:hom_of_linear (linear_id X).
pose T : set X := fun x => True /\ U (A x).
have hA x : has_norm_differential NX NX setT A x L :=
  @norm_affine_dilation_differential R X NX hNX alpha c x.
have hClassA k : norm_class hNX hNX setT A k.
  have hLin := @norm_class_linear R X X NX NX hNX hNX setT L k
    (fun x _ => norm_differential_interior (hA x)) (norm_differential_bounded (hA 0)).
  have hConst := @norm_class_constant R X X NX NX hNX hNX setT c k
    (fun x _ => norm_differential_interior (hA x)).
  apply: (norm_class_domain_agreement _ (norm_class_add hLin hConst))=> x _.
  by rewrite /A /L hom_scaleE hom_of_linearE.
have hOpenT : @open RX T := @norm_class_zero_open_preimage R X X NX NX hNX hNX
  setT U A (norm_class_continuous (hClassA 0%N)) hOpen.
have hInt z (hz : T z) : norm_domain_interior NX T z :=
  (@norm_domain_interior_neighbourhood R X NX hNX T z).2 (open_nbhs_nbhs (conj hOpenT hz)).
have hSource (z : X) : (`[p,q] : set X) z -> (`[a,b] : set X) (A z).
  move=> hz; exact: hMap z hz.
have hTarget (z : X) : (`[p,q] : set X) z -> T z.
  move=> hz; split; first exact I.
  exact: hIU (A z) (hSource z hz).
pose GF (x : X) := G (A x)-f c.
pose VF (x : X) := alpha*:V (A x).
pose WF (x : X) := (alpha*alpha)*:W (A x).
have hGClass : norm_class hNX hN T GF 2%N.
  have hCompose := norm_class_composition (hClassA 2%N) hG.
  have hConst := @norm_class_constant R X E NX N hNX hN T (f c) 2%N hInt.
  exact: norm_class_subtract hCompose hConst.
have hFMatch z : (`[p,q] : set X) z -> GF z=F z.
  move=> hz; by rewrite /GF -(hEq (A z) (hSource z hz)).2.
have hComp (g rate : X -> E) :
    (forall z, U z -> has_norm_differential NX N U g z (scalar_coefficient_linear_map (rate z))) ->
    forall z, T z -> has_norm_differential NX N T (fun x => g (A x)) z
      (scalar_coefficient_linear_map (alpha*:rate (A z))).
  move=> hg z hz.
  have hC := norm_differential_chain hNX hNX hN (hA z) (hg (A z) hz.2).
  have he : hom_comp (scalar_coefficient_linear_map (rate (A z))) L =
      scalar_coefficient_linear_map (alpha*:rate (A z)).
    apply: hom_ext=> x.
    rewrite hom_compE /L hom_scaleE hom_of_linearE /=.
    change ((alpha*x)*:rate (A z) = x*:(alpha*:rate (A z))).
    by rewrite scalerA mulrC.
  by rewrite he in hC.
have hDiffF z (hz : T z) : has_norm_differential NX N T GF z (scalar_coefficient_linear_map (VF z)).
  have hConst := @norm_differential_constant R X E NX N hNX hN T z (f c) (hInt z hz).
  have h := @norm_differential_subtract R X E NX N hNX hN T
    (fun x => G (A x)) (fun _=>f c) z _ 0 (hComp G V hDG z hz) hConst.
  by rewrite subr0 in h.
have hDiffV z (hz : T z) : has_norm_differential NX N T VF z (scalar_coefficient_linear_map (WF z)).
  have h := @norm_differential_scale R X E NX N hNX hN T
    (fun x=>V (A x)) z _ alpha (hComp V W hDV z hz).
  have he : alpha*:scalar_coefficient_linear_map (alpha*:W (A z)) = scalar_coefficient_linear_map (WF z).
    apply: hom_ext=> x; rewrite hom_scaleE.
    change (alpha*:(x*:(alpha*:W (A z))) = x*:( (alpha*alpha)*:W (A z))).
    rewrite !scalerA.
    have hScalar : (alpha*x)*alpha = x*(alpha*alpha) by ring.
    by rewrite hScalar.
  by rewrite he in h.
have hDerivG z (hz : (`[a,b] : set X) z) : D a b f z=V z :=
  @mk2_interval_derivative_from_ambient a b z f G U (V z) hab hz hOpen
    (fun x hx _ => esym (hEq x hx).2) (hDG z (hIU z hz)).
have hDerivV z (hz : (`[a,b] : set X) z) : D a b (D a b f) z=W z :=
  @mk2_interval_derivative_from_ambient a b z (D a b f) V U (W z) hab hz hOpen
    (fun x hx _ => esym (hDerivG x hx)) (hDV z (hIU z hz)).
have hDerivF z (hz : (`[p,q] : set X) z) : D p q F z=VF z :=
  @mk2_interval_derivative_from_ambient p q z F GF T (VF z) hpq hz hOpenT
    (fun x hx _ => hFMatch x hx) (hDiffF z (hTarget z hz)).
split.
- apply: (@norm_relative_extension_class R X E NX N hNX hN `[p,q] `[p,q] F 2%N T GF).
  split; first exact hGClass.
  split; first exact hTarget.
  by move=> z hz; split=> //; rewrite hFMatch.
- move=> z hz; split.
  + by rewrite (hDerivF z hz) (hDerivG (A z) (hSource z hz)).
  + have hA2 := @mk2_interval_derivative_from_ambient p q z (D p q F) VF T (WF z)
      hpq hz hOpenT (fun x hx _ => esym (hDerivF x hx)) (hDiffV z (hTarget z hz)).
    by rewrite hA2 (hDerivV (A z) (hSource z hz)).
Qed.
End BendingParameterChange.
