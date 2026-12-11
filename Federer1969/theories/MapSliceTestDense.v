(** Federer (1969), 4.3.1, p. 437: "Using 4.1.2 we select a countable
    F_K dense subset C of D^(m-n)(U)."

    For a compact K in U the seminorm F_K(psi) = sup {||psi(x)||,
    ||d psi(x)|| : x in K} (4.1.12, p. 367) is controlled by finitely
    many scalar coordinates of psi and d psi, restricted to K.  These
    are continuous functions on the compact metric space K, and the
    countable approximation of compact scalar coordinates (2.5.20,
    p. 114, as used for 4.1.29, p. 387) gives a countable subset of
    D^k(U) which is dense for F_K.  The degree k stands for m - n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals topology.
From Federer Require Import Hom RealNormUP NormMetric LinearBasis
  FiniteDualDimension Annihilator NormDifferentialUP NormFiniteLinearBound
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms SmoothCompactSet
  SmoothFunctionTopology SmoothFunctionSeminormFamily
  SmoothDerivativeSeminormUP SmoothFunctionSpaceUP SmoothTestSpaces
  SmoothTestEvaluation SmoothTestCompactContinuous
  CompactContinuousDomainFields CompactContinuousVectorFields
  ContinuousVectorFamily CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentTestExteriorDerivative
  SmoothCurrentExteriorDerivative CurrentFlatFormSeminormLaws
  CurrentFlatFormSeminormSealed CompactFunctionSpaceUP CompactFunctionSpace
  CompactFunctionSpaceLaws MetricSubsetBackground CompactMetricSubset
  CompactMetricSeparability CompactContinuousCoordinateRestriction
  CompactCoordinateCountableApproximation ScalarNormExtendedEmbedding.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceTestDense.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N k:nat.
Local Notation X:=(R_n R N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation evU d:=(@current_test_value R h2 N U hU d).
Local Notation AN d:=(@current_form_comass R h2 N d).
Local Notation hAN d:=(@current_form_comass_real_norm R h2 N d).
Local Notation ZK d:=(A_m X R^o d).
Local Notation E d:=(@current_smooth_space R h2 N U hU d).
Local Notation ev d:=(@current_smooth_value R h2 N U hU d).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation Dk d:=(@current_smooth_derivatives R h2 N U hU d).
Local Notation hD d:=(@current_smooth_derivative_laws R h2 N U hU d).
Local Notation nu d:=(smooth_function_derivative_seminorm (hD d)).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation TD:=(@current_test_exterior_derivative R h2 N k U hU).
Local Notation Flat K:=(@current_flat_test_seminorm R h2 N k U hU K).

(** Source for [map_slice_test_value_continuous]: the values of a test
    form are continuous on R^N, Federer 4.1.1, p. 344, as used for the
    countable F_K dense subset in 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_test_value_continuous d (psi:DT d):
  continuous (evU d psi:XT->real_norm_metric_space (hAN d)).
Proof.
exact:(@smooth_test_compact_continuous_field R X (ZK d) NX (AN d) hNX
  (hAN d) U (E d) (ev d) (hE d) psi).1.1.
Qed.

(** Source for [map_slice_test_value_sub]: test forms are added
    pointwise, Federer 4.1.1, pp. 344-345, as used in 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_test_value_sub d (psi chi:DT d) x:
  evU d (psi-chi) x=evU d psi x-evU d chi x.
Proof.
have h:=@smooth_test_values_linear R X (ZK d) NX (AN d) hNX (hAN d) U
  (E d) (ev d) (hE d) (-1) chi psi.
have->:psi-chi=(-1)*:chi+psi by rewrite scaleN1r addrC.
have hx:=congr1 (fun g:X->ZK d=>g x) h.
rewrite /= in hx.
change (smooth_test_value (hE d) ((-1)*:chi+psi) x=
  smooth_test_value (hE d) psi x-smooth_test_value (hE d) chi x).
rewrite hx.
by rewrite scaleN1r addrC.
Qed.

(** Source for [map_slice_flat_test_pointwise_bound]: F_K(psi) =
    sup {||psi(x)||, ||d psi(x)|| : x in K}, Federer 4.1.12, p. 367;
    hence pointwise bounds on K bound F_K(psi), as used in 4.3.1,
    p. 437.  Supporting lemma. *)
Lemma map_slice_flat_test_pointwise_bound (K:smooth_compact_set hNX U)
    (psi:DT k) (b:R):
  0<=b->(forall x,smooth_compact_carrier K x->AN k (evU k psi x)<=b)->
  (forall x,smooth_compact_carrier K x->AN k.+1 (evU k.+1 (TD psi) x)<=b)->
  Flat K psi<=b.
Proof.
move=>hb hPsi hDPsi.
rewrite /current_flat_test_seminorm current_flat_form_seminorm_formula ge_max.
apply/andP;split.
- apply:(smooth_derivative_seminorm_least
    (smooth_function_derivative_seminorm_laws (hD k) K 0%N))=>// i.
  rewrite leqn0=>/eqP->x hx.
  have hxU:=smooth_compact_in_domain K x hx.
  rewrite (@smooth_derivative_zero_norm R X (ZK k) NX (AN k) hNX (hAN k) U
    (E k) (ev k) (Dk k) (hD k) (inc k psi) x hxU).
  exact:hPsi x hx.
- rewrite -(@current_test_exterior_derivative_inclusion R h2 N k U hU psi).
  apply:(smooth_derivative_seminorm_least
    (smooth_function_derivative_seminorm_laws (hD k.+1) K 0%N))=>// i.
  rewrite leqn0=>/eqP->x hx.
  have hxU:=smooth_compact_in_domain K x hx.
  rewrite (@smooth_derivative_zero_norm R X (ZK k.+1) NX (AN k.+1) hNX
    (hAN k.+1) U (E k.+1) (ev k.+1) (Dk k.+1) (hD k.+1) (inc k.+1 (TD psi))
    x hxU).
  exact:hDPsi x hx.
Qed.

(** Source for [map_slice_basis_comass_bound]: a covector is bounded by
    its coordinates, ||w|| <= sum_i |w_i| ||e_i|| (1.8.1, p. 38), as
    used for the countable F_K dense subset in 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_basis_comass_bound d p (e:'I_p->ZK d) (he:is_basis e)
    (w:ZK d) (delta:R):
  (forall i,`|dual_basis he i w|<=delta)->
  AN d w<=delta*\sum_i AN d (e i).
Proof.
move=>hw.
rewrite {1}(basis_vector_expansion he w).
apply:(le_trans (real_seminorm_sum (hAN d).1 _)).
rewrite mulr_sumr;apply:ler_sum=>i _.
rewrite (real_seminorm_scale (hAN d).1).
apply:ler_wpM2r;first exact:(real_seminorm_nonnegative (hAN d).1).
exact:hw.
Qed.

(** Source for [map_slice_test_flat_dense]: "Using 4.1.2 we select a
    countable F_K dense subset C of D^(m-n)(U)", Federer 4.3.1,
    p. 437.  Supporting lemma: the countable set exists for every
    compact K in U and every degree k. *)
Theorem map_slice_test_flat_dense (K:smooth_compact_set hNX U):
  exists C:set (DT k),countable C /\
    forall (psi:DT k) (eps:R),0<eps->exists chi,C chi /\ Flat K (psi-chi)<eps.
Proof.
have[d1 [b1 hb1]]:=@current_form_finite_basis R h2 N k.
have[d2 [b2 hb2]]:=@current_form_finite_basis R h2 N k.+1.
pose KX:set XT:=smooth_compact_carrier K.
have hK:@compact XT KX:=smooth_compact_is_compact K.
pose KY:=[the metricType R of metric_subset KX].
have hWhole:@compact KY setT:=@compact_metric_subset_whole R XT KX hK.
have[B hB]:=@compact_metric_countable_open_base R KY hWhole.
pose CF:=compact_function_space R KY.
pose evc:=@compact_function_evaluate R KY.
have hCF:=@compact_function_space_specification R KY.
have hL d p (e:'I_p->ZK d) (he:is_basis e) (a:'I_p):
    norm_bounded_linear (AN d) (fun t:R^o=>`|t|) (dual_basis he a).
  exact:(@norm_finite_linear_bounded R (ZK d) R^o (AN d) (fun t:R^o=>`|t|)
    (hAN d) (@scalar_absolute_value_norm R) p e he (dual_basis he a)).
have hR1 (psi:DT k) (a:'I_d1):exists u:CF,forall z:KY,
    evc u z=dual_basis hb1 a (evU k psi (val z)).
  have h:=(@compact_continuous_coordinate_restriction R XT (ZK k) (AN k)
    (hAN k) KX hK (dual_basis hb1 a) (hL _ _ _ hb1 a) (evU k psi)
    (@map_slice_test_value_continuous k psi)).
  exact:h.
have hR2 (psi:DT k) (a:'I_d2):exists u:CF,forall z:KY,
    evc u z=dual_basis hb2 a (evU k.+1 (TD psi) (val z)).
  exact:(@compact_continuous_coordinate_restriction R XT (ZK k.+1)
    (AN k.+1) (hAN k.+1) KX hK (dual_basis hb2 a) (hL _ _ _ hb2 a)
    (evU k.+1 (TD psi)) (@map_slice_test_value_continuous k.+1 (TD psi))).
pose coordinate (psi:DT k) (i:'I_(d1+d2)):CF:=
  match fintype.split i with
  | inl a=>projT1 (cid (hR1 psi a))
  | inr a=>projT1 (cid (hR2 psi a))
  end.
pose c:=\sum_i AN k (b1 i)+\sum_i AN k.+1 (b2 i).
have hS1:0<=\sum_i AN k (b1 i).
  by apply:sumr_ge0=>i _;exact:(real_seminorm_nonnegative (hAN k).1).
have hS2:0<=\sum_i AN k.+1 (b2 i).
  by apply:sumr_ge0=>i _;exact:(real_seminorm_nonnegative (hAN k.+1).1).
have hc:0<=c by exact:addr_ge0.
have hCoord (psi chi:DT k) (i:'I_(d1+d2)) (z:KY):
    `|evc (coordinate psi i-coordinate chi i) z|<=
      compact_function_norm evc (coordinate psi i-coordinate chi i).
  exact:(@compact_function_evaluation_bound R KY CF evc hCF).
have hControl (psi chi:DT k):setT psi->setT chi->forall delta:R,0<=delta->
    (forall i,compact_function_norm evc (coordinate psi i-coordinate chi i)
      <=delta)->Flat K (psi-chi)<=c*delta.
  move=>_ _ delta hDelta hAll.
  apply:map_slice_flat_test_pointwise_bound.
  - exact:mulr_ge0.
  - move=>x hx.
    pose z:KY:=@exist XT (fun x=>x \in KX) x (mem_set hx).
    have hw:=@map_slice_basis_comass_bound k d1 b1 hb1 (evU k (psi-chi) x)
      delta.
    apply:(le_trans (hw _)).
      move=>a;rewrite map_slice_test_value_sub linearB /=.
      have hi:=hAll (fintype.unsplit (inl a)).
      have hz:=hCoord psi chi (fintype.unsplit (inl a)) z.
      rewrite /evc (compact_function_evaluation_subtract hCF) -/evc in hz.
      rewrite /coordinate fintype.unsplitK /= in hz hi.
      rewrite (projT2 (cid (hR1 psi a)) z) (projT2 (cid (hR1 chi a)) z)
        in hz.
      exact:(le_trans hz hi).
    by rewrite mulrC /c ler_wpM2r// lerDl.
  - move=>x hx.
    pose z:KY:=@exist XT (fun x=>x \in KX) x (mem_set hx).
    have hw:=@map_slice_basis_comass_bound k.+1 d2 b2 hb2
      (evU k.+1 (TD (psi-chi)) x) delta.
    apply:(le_trans (hw _)).
      move=>a;rewrite linearB map_slice_test_value_sub linearB /=.
      have hi:=hAll (fintype.unsplit (inr a)).
      have hz:=hCoord psi chi (fintype.unsplit (inr a)) z.
      rewrite /evc (compact_function_evaluation_subtract hCF) -/evc in hz.
      rewrite /coordinate fintype.unsplitK /= in hz hi.
      rewrite (projT2 (cid (hR2 psi a)) z) (projT2 (cid (hR2 chi a)) z)
        in hz.
      exact:(le_trans hz hi).
    by rewrite mulrC /c ler_wpM2r// lerDr.
have[A [hA [_ hDense]]]:=@compact_coordinate_countable_approximation R
  (DT k) (Flat K) setT KY CF evc hCF B hWhole hB (d1+d2) coordinate c hc
  hControl.
exists A;split;first exact:hA.
move=>psi eps heps;exact:hDense psi I eps heps.
Qed.
End MapSliceTestDense.
