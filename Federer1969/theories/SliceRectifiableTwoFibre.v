(** Federer (1969), 4.3.8 (2), p. 444: the fibre field and the fibre
    integrals of the last two lines of the computation,
      int_(f^-1{y}) <zeta(x), psi(x)> dH^(m-n) x.

    Representation choices.  (H^(m-n) restricted f^-1{y}) ^ zeta is
    read, as in 4.1.7, p. 356, as H^(m-n) ^ zeta_y with the fibre
    field zeta_y(x) = zeta(x) if F(x) = y and zeta_y(x) = 0 otherwise;
    since zeta = 0 off W, f^-1{y} may be replaced by F^-1{y}.  The
    fibre integral L_psi(y) is the real number c with
      int <zeta_y(x), psi(x)> dH^(m-n) x = c
    when there is one, and 0 otherwise.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureDensityNullSets ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear SmoothCompactSet
  SmoothTestSpaces CurrentSpaces SummableRealFunctionUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionSourceRestriction PartialZeroExtension
  PartialMappingMultiplicity CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus NormDifferentialUP SliceRectifiableZeta.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoFibre.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [slice_rectifiable_fibre_field]: the (m-n)-vectorfield
    of "(H^(m-n) restricted f^-1{y}) ^ zeta", Federer 4.3.8 (2),
    p. 444, read with 4.1.7, p. 356: zeta on F^-1{y}, 0 elsewhere.
    Definition (see the header). *)
Definition slice_rectifiable_fibre_field (y:Y) (x:X):exterior_power X k:=
  if pselect (F x=y) then zeta x else 0.

Local Notation ff:=slice_rectifiable_fibre_field.

(** Source for [slice_rectifiable_fibre_integral]: "int_(f^-1{y})
    <zeta(x), psi(x)> dH^(m-n) x", Federer 4.3.8 (2), p. 444, fifth
    line of the computation.  Definition: the real value of the
    integral when there is one, 0 otherwise (see the header). *)
Definition slice_rectifiable_fibre_integral (psi:DT k) (y:Y):R:=
  xget 0 [set c:R|is_measure_integral Hk (real_total_integrand (fun x=>
    pairing (ff y x) (tX k psi x))) c%:E].

(** Source for [slice_rectifiable_fibre_integral_spec]: the fibre
    integral of Federer 4.3.8 (2), p. 444, is the value of the
    integral whenever that value is real.  Supporting lemma. *)
Lemma slice_rectifiable_fibre_integral_spec (psi:DT k) y (c:R):
  is_measure_integral Hk (real_total_integrand (fun x=>
    pairing (ff y x) (tX k psi x))) c%:E->
  slice_rectifiable_fibre_integral psi y=c.
Proof.
move=>hc;rewrite /slice_rectifiable_fibre_integral.
set P:=[set _|_];have:P (xget 0 P) by apply:xgetPex;exists c.
by move/(measure_integral_unique hc)=>[->].
Qed.

(** Source for [slice_rectifiable_two_fibre_zero]: <zeta_y(x), w> = 0
    unless x is in W and F(x) = y, Federer 4.3.8, p. 444 ("zeta(x) =
    0 for all other x").  Supporting lemma. *)
Lemma slice_rectifiable_two_fibre_zero y x (w:A_m X R^o k):
  ~(W x /\ F x=y)->pairing (ff y x) w=0.
Proof.
move=>hn;rewrite -pairing_leftE /ff.
case:pselect=>hFx;last by rewrite linear0.
case:(eqVneq (zeta x) 0)=>[->|hz];first by rewrite linear0.
by case:hn;split=>//;case:(slice_rectifiable_zeta_nonzero_locus hz).
Qed.

(** Source for [slice_rectifiable_two_fibre_graph]: the integrand of
    the inner integral of 3.2.22 (3), p. 258, for the weight
    Phi(f(x)) <zeta(x), w(x)> on W, is Phi(y) <zeta_y(x), w(x)> on
    f^-1{y}, Federer 4.3.8 (2), p. 444, last two lines of the
    computation ("int_E int_(f^-1{y}) ... dL^n y", with Phi = 1_E).
    Supporting lemma. *)
Lemma slice_rectifiable_two_fibre_graph (Phi:Y->R) (w:X->A_m X R^o k)
    (r:X->R) y x t:
  (forall x,r x=Phi (F x)*pairing (zeta x) (w x))->
  partial_function_graph (partial_function_zero_extension 0
    (partial_mapping_fibre fW y)
    (partial_function_source_restrict W (real_total_integrand r))) x t<->
  partial_function_graph (real_total_integrand (fun x=>
    Phi y*pairing (ff y x) (w x))) x t.
Proof.
move=>hr;rewrite partial_function_zero_extension_graph
  real_total_integrand_graph.
have hE:W x/\F x=y->(r x)%:E=(Phi y*pairing (ff y x) (w x))%:E.
  move=>[_ hFx];rewrite hr /ff;case:pselect=>[hp|//];by rewrite /= hFx.
split.
- case=>[[[hWx hFx] [_ hg]]|[hn ->]].
    by move/real_total_integrand_graph:hg=><-;rewrite hE.
  by rewrite slice_rectifiable_two_fibre_zero // mulr0.
- move=><-;case:(pselect (W x/\F x=y))=>hx.
    by left;split=>//;split;[exact:hx.1|apply/real_total_integrand_graph;
      exact:hE].
  by right;split=>//;rewrite slice_rectifiable_two_fibre_zero // mulr0.
Qed.

(** Source for [slice_rectifiable_two_fibre_null]: for y outside f(W)
    the fibre field vanishes and its integral is 0, Federer 4.3.8 (2),
    p. 444 (f^-1{y} is empty).  Supporting lemma. *)
Lemma slice_rectifiable_two_fibre_null (psi:DT k) y:~(F @` W) y->
  is_measure_integral Hk (real_total_integrand (fun x=>
    pairing (ff y x) (tX k psi x))) 0%:E.
Proof.
move=>hy;have hm:=@hausdorff_measure_is_measure R XI k.
apply:(measure_integral_graph_equivalent _ (measure_extended_zero_integral
  hm))=>x t;rewrite real_total_integrand_graph.
rewrite slice_rectifiable_two_fibre_zero;first by split=><-.
by move=>[hWx hFx];apply:hy;exists x.
Qed.

End SliceRectifiableTwoFibre.
