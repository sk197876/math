(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormRegularity NormClassOneUP
  NormDifferentialUP NormDifferentialDirectional NormIteratedDirectionalUP NormIteratedDirectionalLaws
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness EuclideanLebesgueDimensions
  LocallyIntegrableVectorFieldUP SmoothingConvolutionUP CompactScalarKernelDirectional
  CompactSmoothConvolutionExistence CompactSmoothConvolutionDirectional
  ContinuousMultilinearUP ContinuousMultilinearSealed NormHigherMultiPartialUP
  MultiPartialOrderedIdentification SymmetricMultiIndices SymmetricIndexBounds
  SymmetricMonomials SymmetricExponentWords FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Section ConvolutionMultiPartial.
Variable R:realType.
Variable n:nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hR := (@scalar_absolute_value_norm R).
Variable Y:lmodType R.
Variable NY:Y->R.
Hypothesis hNY:is_real_norm NY.
Hypothesis hY:is_complete_metric_space (real_norm_metric_space hNY).
Variable f:X->Y.
Hypothesis hSep : is_separable_normed_space hNY.
Hypothesis hField : @is_locally_integrable_vector_field R X Y N NY hN hNY
  (@euclidean_lebesgue_measure R n) f.
Variable psi:X->R.
Hypothesis hPsi:norm_class_all_orders hN hR (fun _=>True) psi.
Variable r:R.
Hypothesis hOff:forall z,r<N z ->psi z=0.
Variable g:X->Y.
Hypothesis hConvolution:is_smoothing_convolution hNY psi f g.

(** Iterate the compact kernel derivative formula in the order of the
    coordinate word. Each intermediate integral uses the same input. *)
Local Lemma gt_7_3_iterated_kernel (s:seq X):
  exists (theta:X->R) (q:X->Y),
    norm_class_all_orders hN hR (fun _=>True) theta /\
    (forall z,r<N z ->theta z=0) /\
    is_smoothing_convolution hNY theta f q /\
    (forall a,has_norm_iterated_directional (fun t:R^o=>`|t|) (fun _=>True) psi s a (theta a)) /\
    (forall a,has_norm_iterated_directional NY (fun _=>True) g s a (q a)).
Proof.
elim:s=>[|v s [theta [q [hTheta [hThetaOff [hQ [hIterTheta hIterQ]]]]]]].
- exists psi,g; split=>//; split=>//; split=>//; split; by move=>a; split.
- have [theta' [D [hTheta' [hTheta'Off [hD hDir]]]]]:=
    @compact_scalar_kernel_directional_exists R n theta r v hTheta hThetaOff.
  have [q' hQ']:=@compact_smooth_convolution_exists R n Y NY hNY hY hSep f hField
    theta' hTheta' r hTheta'Off.
  exists theta',q'; split=>//; split=>//; split=>//; split=>a.
  + exists theta; split.
    * move=>x y hy; exact:(@norm_iterated_directional_unique R X R^o (fun t:R^o=>`|t|)
        hR (fun _=>True) psi s x (theta x) y (hIterTheta x) hy).
    * split.
      - exists 1; split; first exact:ltr01.
        move=>t _; exists (theta (a+t*:v)); exact:hIterTheta.
      - rewrite -(hDir a).
        exact:(norm_differential_directional_limit hN hR (hD a) v).
  + exists q; split.
    * move=>x y hy; exact:(@norm_iterated_directional_unique R X Y NY hNY
        (fun _=>True) g s x (q x) y (hIterQ x) hy).
    * split.
      - exists 1; split; first exact:ltr01.
        move=>t _; exists (q (a+t*:v)); exact:hIterQ.
      - exact:(@compact_smooth_convolution_directional_derivative R n Y NY hNY
          f q q' theta theta' r hField hTheta hThetaOff hTheta'Off hQ hQ'
          v D hD hDir a).
Qed.

Local Notation P := (fun j=>@ContinuousMultilinear.space R j X R^o N (fun t:R^o=>`|t|) hN hR).
Local Notation ep := (fun j=>@ContinuousMultilinear.evaluation R j X R^o N (fun t:R^o=>`|t|) hN hR).
Local Notation PN := (fun j=>@ContinuousMultilinear.norm R j X R^o N (fun t:R^o=>`|t|) hN hR).
Local Notation hP := (fun j=>@ContinuousMultilinear.laws R j X R^o N (fun t:R^o=>`|t|) hN hR).
Local Notation Z := (fun j=>@ContinuousMultilinear.space R j X Y N NY hN hNY).
Local Notation ez := (fun j=>@ContinuousMultilinear.evaluation R j X Y N NY hN hNY).
Local Notation ZN := (fun j=>@ContinuousMultilinear.norm R j X Y N NY hN hNY).
Local Notation hZ := (fun j=>@ContinuousMultilinear.laws R j X Y N NY hN hNY).

(** Source for [gt_7_3_convolution_multi_partial]: Lemma 7.3,
    p. 150, the classical derivative of a mollification is obtained by
    putting the derivative on the kernel. *)
Theorem gt_7_3_convolution_multi_partial k (alpha:symmetric_indices n k) (theta:X->R) (q:X->Y):
  (forall a,has_norm_multi_partial N ep PN (fun _=>True) psi alpha a (theta a)) ->
  (forall a,has_norm_multi_partial N ez ZN (fun _=>True) g alpha a (q a)) ->
  (forall z, r < N z -> theta z = 0) /\
  is_smoothing_convolution hNY theta f q.
Proof.
move=>hTheta hQ.
pose nu:=symmetric_monomial_word idfun (symmetric_indices_unbound alpha).
have hSize:size nu=k by rewrite /nu symmetric_monomial_word_size symmetric_indices_unbound_degree.
have hCount i:count_mem i nu=symmetric_indices_unbound alpha i.
  have h:=congr1 (fun a:symmetric_multi_index n=>a i) (symmetric_exponent_word_count_monomial (symmetric_indices_unbound alpha)).
  by rewrite /symmetric_exponent_word_count ffunE in h.
have [theta' [q' [_ [hOff' [hConv [hIterTheta hIterQ]]]]]]:=
  @gt_7_3_iterated_kernel [seq (@coordinate_basis R n) i|i<-nu].
have hSameTheta:theta=theta'.
  apply:funext=>a.
  have hIter:=@norm_multi_partial_to_ordered R n R^o (fun t:R^o=>`|t|) hR P ep PN hP
    (fun _=>True) psi k alpha nu a (theta a) hSize hCount (hTheta a).
  exact:(norm_iterated_directional_unique hR hIter (hIterTheta a)).
have hSameQ:q=q'.
  apply:funext=>a.
  have hIter:=@norm_multi_partial_to_ordered R n Y NY hNY Z ez ZN hZ
    (fun _=>True) g k alpha nu a (q a) hSize hCount (hQ a).
  exact:(norm_iterated_directional_unique hNY hIter (hIterQ a)).
by rewrite hSameTheta hSameQ; split.
Qed.
End ConvolutionMultiPartial.
