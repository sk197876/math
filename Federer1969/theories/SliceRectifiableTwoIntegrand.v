(** Federer (1969), 4.3.8 (2), p. 444: the integrand identity in the
    proof of (2),
      <xi(x) restricted <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)>, psi(x)>
        = <zeta(x), psi(x)> ap J_n f(x),
    which turns the third line of Federer's chain into the fourth.
    In the library the identity is between (m-n)-vectors:
      xi(x) restricted (/\^n ap Df(x)) Omega = ap J_n f(x) zeta(x),
    with the degree (k+n)-n identified with k (exterior_reindex).

    Hypotheses at x: x in W, xi(x) simple, Tan^m(H^m restricted W, x)
    associated with xi(x), and f approximately differentiable at x
    with an approximate Jacobian (3.2.20, p. 256).  By the hypotheses
    of 4.3.8 and 3.2.19 these hold at H^m almost all x in W; this is
    to be used in the proof of (2).

    Proof detail supplied (Federer leaves it implicit): where
    ap J_n f(x) > 0 the identity is the definition of zeta; where
    ap J_n f(x) = 0 both sides vanish, since |xi(x) restricted (/\^n
    ap Df(x)) Omega| = ap J_n f(x) |xi(x)| (slice_rectifiable_
    contraction_norm, the computation of p. 445). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps HausdorffMeasure MeasureUP MeasureRestriction
  ExteriorGrading ExteriorNorm ExteriorHomogeneousProducts
  AlternatingForms AlternatingDual LeftInterior ModuleQuotient
  AssociatedSubspace PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction MeasureApproximateTangentUP
  MeasureApproximateDifferentialUP MeasureApproximateDifferentialUniqueness
  PartialExteriorNormUP MeasureApproximateJacobianUP
  CurrentRectifiableFieldUP MapSliceBallForm SliceRectifiableDifferential
  SliceRectifiableZeta SliceRectifiableZetaNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoIntegrand.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation EN d z:=(exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R d) z).
Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation hn:=(leq_addl k n).

(** Source for [slice_rectifiable_approximate_jacobian_graph]: "ap J_n
    f(x)" for x with Tan^m(H^m restricted W, x) associated with xi(x),
    Federer 4.3.8, p. 444, with 3.2.16, p. 253, and 3.2.20, p. 256: an
    approximate Jacobian j of f at x is the norm of /\_n of the
    partial map ap Df(x) on the space associated with xi(x).
    Supporting lemma; the proof of slice_rectifiable_jacobian_graph
    without the hypothesis j > 0. *)
Lemma slice_rectifiable_approximate_jacobian_graph x (j:R):
  measure_approximate_tangent_cone hNX HW (k+n) x=
    [set v|FedererSimple.T (xi x) v]->
  has_measure_approximate_jacobian HW (k+n) n fW x j->
  exists d:partial_function X Y,is_partial_exterior_norm n d j /\
    forall v w,partial_function_graph d v w<->
      FedererSimple.T (xi x) v /\ Df x v=w.
Proof.
move=>hTan [d [[hDiff hd] hNorm]].
have hHW:is_measure HW.
  exact:(measure_restrict_is_measure (hausdorff_measure_is_measure _ _)).
have hE:=slice_rectifiable_differential_spec hDiff.
exists d;split;first exact:hNorm.
move=>v w;split.
- move=>/(hd v w).1 [hv [D [hD <-]]].
  have hv':FedererSimple.T (xi x) v by move:hv;rewrite hTan.
  split;first exact:hv'.
  exact:(measure_approximate_linear_maps_agree_on_cone hNY hHW hE hD hv).
- move=>[hv <-];apply:(hd v _).2;split;first by rewrite hTan.
  by exists (slice_rectifiable_differential xi F x).
Qed.

(** Source for [slice_rectifiable_contraction_jacobian]: "<xi(x)
    restricted <Y_1 ^ ... ^ Y_n, /\^n ap Df(x)>, psi(x)> = <zeta(x),
    psi(x)> ap J_n f(x)", the step from the third to the fourth line
    of the computation in the proof of Federer 4.3.8 (2), p. 444, at
    each x in W where xi(x) is simple, Tan^m(H^m restricted W, x) is
    associated with xi(x) and f has an approximate Jacobian.
    Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_contraction_jacobian x:
  W x->simple (xi x)->
  measure_approximate_tangent_cone hNX HW (k+n) x=
    [set v|FedererSimple.T (xi x) v]->
  (exists j,has_measure_approximate_jacobian HW (k+n) n fW x j)->
  exterior_reindex (addnK n k)
    (left_interior h2 hn (xi x) (A_m_dual (Df x) Omega))=J x*:zeta x.
Proof.
move=>hW hs hTan hj.
have hJx:has_measure_approximate_jacobian HW (k+n) n fW x (J x).
  exact:(xgetPex 0 hj).
have [d [hNorm hGraph]]:=slice_rectifiable_approximate_jacobian_graph hTan hJx.
have [hpos|hle]:=ltP 0 (J x).
- have hx:slice_rectifiable_zeta_locus xi F x by [].
  rewrite slice_rectifiable_zetaE // scalerA mulfV ?scale1r //.
  by rewrite gt_eqF.
- have h0:J x=0.
    by apply/le_anti;rewrite hle (partial_exterior_norm_nonnegative hNorm).
  rewrite h0 scale0r.
  have hN:=slice_rectifiable_contraction_norm h2 hW hs hGraph hNorm.
  move:hN;rewrite h0 mul0r=>/eqP;rewrite exterior_norm_eq0=>/eqP ->.
  have hr p q (e:p=q):exterior_reindex e (0:exterior_power X p)=0.
    by case:q/e.
  exact:hr.
Qed.

End SliceRectifiableTwoIntegrand.
