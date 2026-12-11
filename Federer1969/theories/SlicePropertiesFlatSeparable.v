(** Federer (1969), 4.3.2 (5), pp. 438-439: L^n measurability of the
    slice map y |-> <T,f,y> with values in F_(m-n,K)(U).

    Proof, p. 439: "The hypothesis of (5) implies that F_(m-n,K)(U) is
    F_K separable (see 4.1.29), hence L^n measurability of the function
    <T,f,.> follows from the fact that, whenever Q in F_(m-n,K)(U),
    F_K(Q - <T,f,y>) = sup{Q(psi) - (-1)^(n(m-n)) <xi_psi(y), Y_1 ^ ...
    ^ Y_n> : psi in C, F_K(psi) <= 1} for L^n almost all y, where C and
    the L^n measurable functions xi_psi are chosen as in 4.3.1."

    The degree m - n is k.  The slice map is represented by a total map
    g from R^n to the normed space F_(k,K)(U) (4.1.12, the library's
    flat_current_space with the norm F_K); g(y) = <T,f,y> whenever the
    slice lies in F_(k,K)(U), which holds for L^n almost all y by (4).
    Recorded proof details:
    - the measurability criterion is that of closed balls about all
      points of a separable metric space (2.3.2, with a countable dense
      set from 4.1.29);
    - Federer's supremum formula is used in the form: for Z with F_K(Z)
      finite, F_K(Z) <= r iff |Z(chi)| <= r for every chi in C with
      F_K(chi) <= 1 (an approximation of (1 - d) psi by chi in C);
    - the L^n measurability of y |-> <T,f,y>(chi) (Federer's
      (-1)^(n(m-n)) <xi_chi(y), Y_1 ^ ... ^ Y_n>) is taken from (1) with
      Phi = 1 (federer_4_3_2_1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms CurrentFlatFormSeminormLaws
  CurrentDomain CurrentSpaces CurrentFlatNorm CurrentFlatDualSeminormUP
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  ExtendedSupremumUP FlatCurrentsUP LinearSubspaceRepresentationUP
  FlatCurrentClosure FlatCurrentSpaces SmoothCompactSet SmoothTestSpaces
  LipschitzUP LipschitzNeighbourhoodRetractUP
  FlatCurrentNeighbourhoodRetractSeparability CurrentPointEvaluation
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureCountableClosure MeasureSplit
  MeasurableAlmostModification PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasurableFunctionBorel MeasurableClosedBallsCriterion
  MetricClosedBalls TopologicalBorel CountableOrderIntervals
  ExtendedRealOrderTopology MeasureIntegralUP SummableRealFunctionUP
  EuclideanLebesgueDimensions MapSliceTestDense MapSliceDefinition
  SlicePropertiesIntegral SlicePropertiesRestriction SlicePropertiesFlat.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_le_small]: "approximation" step behind Federer's
    supremum formula in 4.3.2, p. 439: a <= r + d b for all small d > 0
    implies a <= r.  Supporting lemma. *)
Lemma slice_le_small (R:realType) (a r b:R):
  (forall d,0<d->d<1->a<=r+d*b)->a<=r.
Proof.
move=>h;apply/ler_addgt0Pr=>e he.
have hb:0<`|b|+1 by apply:(lt_le_trans ltr01);rewrite lerDr.
pose d:=Num.min (2^-1) (e/(`|b|+1)).
have hd0:0<d by rewrite lt_min invr_gt0 ltr0n divr_gt0.
have hd1:d<1.
  apply:(le_lt_trans (_:d<=2^-1));first by rewrite /d ge_min lexx.
  by rewrite invf_lt1 ?ltr0n // ltr1n.
have hde:d*(`|b|+1)<=e.
  by rewrite -ler_pdivlMr // /d ge_min lexx orbT.
have hdb:d*b<=d*`|b| by apply:ler_wpM2l;[exact:ltW|exact:ler_norm].
have:=h d hd0 hd1;have:=normr_ge0 b;lra.
Qed.

Section SliceFlatSeparable.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation hFlat:=(@current_flat_test_is_seminorm R h2 N k U hU K).
Local Notation FK d T:=(@current_flat_norm R h2 N d U hU K T).

(** Source for [slice_flat_dense_bound]: "F_K(Q - <T,f,y>) = sup{...
    : psi in C, F_K(psi) <= 1}", Federer 4.3.2, p. 439, with C F_K
    dense in D^(m-n)(U) (4.3.1, p. 437), in the form needed for
    closed balls: if F_K(Z) < oo and |Z(chi)| <= r for chi in C with
    F_K(chi) <= 1, then F_K(Z) <= r.  Supporting lemma. *)
Lemma slice_flat_dense_bound (C0:set (DT k)) (Z:C k) (c r:R):
  (forall (psi:DT k) (eps:R),0<eps->exists chi,C0 chi /\
    Flat (psi-chi)<eps)->
  FK k Z=c%:E->
  (forall chi,C0 chi->Flat chi<=1->`|value k Z chi|<=r)->
  (FK k Z<=r%:E)%E.
Proof.
move=>hC hZ hB.
have hc:0<=c.
  rewrite -lee_fin -hZ.
  exact:current_flat_dual_nonnegative.
have hfin:=current_flat_dual_finite_bound hZ.
apply:(extended_supremum_least
  (@CurrentFlatDualSeminorm.laws R h2 N k U hU K (value k Z)))
  =>a [phi [hphi <-]].
rewrite lee_fin.
apply:(@slice_le_small R _ r (c+`|value k Z phi|))=>d hd0 hd1.
pose psi:=(1-d)*:phi.
have[chi [hchi hd]]:=hC psi d hd0.
have hpsi:Flat psi<=1-d.
  rewrite /psi (real_seminorm_scale hFlat) ger0_norm;
    last by rewrite subr_ge0 ltW.
  by apply:ler_piMr;[rewrite subr_ge0 ltW|].
have hchi1:Flat chi<=1.
  have e1:chi=psi+(-1)*:(psi-chi) by rewrite scaleN1r opprB addrC subrK.
  rewrite e1;apply:(le_trans (real_seminorm_triangle hFlat _ _)).
  rewrite (real_seminorm_scale hFlat (-1)) normrN1 mul1r.
  by have:=ltW hd;lra.
have hZchi:=hB chi hchi hchi1.
have hval:value k Z psi=value k Z chi+value k Z (psi-chi).
  by rewrite linearB /= addrC subrK.
have hdiff:`|value k Z (psi-chi)|<=c*d.
  apply:(le_trans (hfin _));apply:ler_wpM2l=>//;exact:ltW.
have hpsiv:value k Z psi=(1-d)*value k Z phi by rewrite linearZ.
have hm:d*value k Z phi<=d*`|value k Z phi|.
  by apply:ler_wpM2l;[exact:ltW|exact:ler_norm].
have:=ler_norm (value k Z chi);have:=ler_norm (value k Z (psi-chi)).
rewrite hpsiv in hval;lra.
Qed.

Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation slice T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation FS:=(@flat_current_space R h2 N k U hU K).
Local Notation inc:=(@flat_current_inclusion R h2 N k U hU K).
Local Notation NF:=(@flat_current_norm R h2 N k U hU K).
Local Notation hNF:=(@flat_current_norm_is_norm R h2 N k U hU K).
Local Notation FT:=(real_norm_metric_space hNF).

Variable T:C (k+n).
Hypothesis hTK:FlatK (k+n) T.
Hypothesis hT:flat (k+n) T.

(** Source for [slice_flat_choice]: "the function mapping y onto
    <T,f,y>", with values in F_(m-n,K)(U) normed by F_K, Federer 4.3.2
    (5), p. 438: g(y) is the member of F_(m-n,K)(U) equal to <T,f,y>
    when there is one, and 0 otherwise.  Definition. *)
Definition slice_flat_choice (y:Y):FT:=xget 0 [set z:FS|inc z=slice T hT y].

(** Source for [slice_flat_choice_value]: "<T,f,y> in F_(m-n,K)(U) for
    L^n almost all y", Federer 4.3.2 (4), p. 438: g(y) = <T,f,y> for
    L^n almost all y.  Supporting lemma. *)
Lemma slice_flat_choice_value:
  measure_almost_everywhere Leb [set y|inc (slice_flat_choice y)=slice T hT y].
Proof.
apply:(measure_almost_everywhere_mono hLeb _
  (federer_4_3_2_4 hLocal hLeast hTK hT)).
move=>y [_ hy].
have[z hz]:=subspace_representation_full
  (@flat_current_space_laws R h2 N k U hU K) hy.
exact:(@xgetPex FS 0 [set z:FS|inc z=slice T hT y] (ex_intro _ z hz)).
Qed.

(** Source for [slice_value_measurable]: "the L^n measurable functions
    xi_psi are chosen as in 4.3.1", Federer 4.3.2, p. 439: y |->
    <T,f,y>(chi) is L^n measurable, by (1) with Phi = 1.  Supporting
    lemma. *)
Lemma slice_value_measurable (chi:DT k):
  is_measure_measurable_function Leb
    (real_total_integrand (fun y=>value k (slice T hT y) chi)).
Proof.
have hB:borel_set (@setT YT) by apply:closed_borel_set;exact:closedT.
have h:=federer_4_3_2_1 hLocal hT chi (slice_indicator_bounded_baire hB).
have e:(fun y=>value k (slice T hT y) chi)=
    (fun y=>@slice_indicator R n setT y*value k (slice T hT y) chi).
  apply:funext=>y;rewrite /slice_indicator.
  by case:(pselect (@setT YT y))=>hy;rewrite ?mul1r //;case:hy.
by rewrite e;exact:h.1.
Qed.

(** Source for [slice_value_band]: measurability of {y : |Q(chi) -
    <T,f,y>(chi)| <= r}, one term of Federer's supremum, 4.3.2, p.
    439.  Supporting lemma. *)
Lemma slice_value_band (chi:DT k) (a r:R):
  measure_measurable Leb [set y | `|a-value k (slice T hT y) chi|<=r].
Proof.
pose v:=fun y=>value k (slice T hT y) chi.
have hv:=slice_value_measurable chi.
have hc1:closed [set e:extended_real_line R|((a-r)%:E<=e)%E].
  exact:order_closed_upper_ray_closed.
have hc2:closed [set e:extended_real_line R|(e<=(a+r)%:E)%E].
  exact:order_closed_lower_ray_closed.
have h1:=measurable_function_borel_preimage hLeb hv (closed_borel_set hc1).
have h2':=measurable_function_borel_preimage hLeb hv (closed_borel_set hc2).
have e:[set y | `|a-v y|<=r]=
    partial_function_preimage (real_total_integrand v)
      [set e:extended_real_line R|((a-r)%:E<=e)%E] `&`
    partial_function_preimage (real_total_integrand v)
      [set e:extended_real_line R|(e<=(a+r)%:E)%E].
  apply/seteqP;split=>y.
    move=>/=;rewrite ler_norml=>/andP [hl hu].
    split;exists (v y)%:E;(split;first exact/real_total_integrand_graph);
      rewrite /= lee_fin;lra.
  move=>[[e1 [/real_total_integrand_graph he1 hl]]
    [e2 [/real_total_integrand_graph he2 hu]]].
  move:hl hu;rewrite -he1 -he2 /= !lee_fin=>hl hu.
  by rewrite ler_norml;apply/andP;split;lra.
rewrite e;apply:measure_measurable_intersection=>//.
  exact:hLeb.
Qed.

(** Source for [slice_flat_choice_measurable]: "The hypothesis of (5)
    implies that F_(m-n,K)(U) is F_K separable (see 4.1.29), hence L^n
    measurability of the function <T,f,.> follows ...", Federer 4.3.2,
    p. 439.  Direct formalisation for the representative g of the
    slice map (slice_flat_choice_value). *)
Lemma slice_flat_choice_measurable:
  @is_metric_lipschitz_neighbourhood_retract R XT U
    (smooth_compact_carrier K)->
  is_measure_measurable_function Leb
    (partial_function_total slice_flat_choice).
Proof.
move=>hRet.
have[D [hDc hDd]]:=
  flat_current_neighbourhood_retract_separable h2 k hU hRet.
have[C0 [hCc hCd]]:=map_slice_test_flat_dense h2 k hU K.
apply:(measurable_total_closed_balls_criterion hLeb hDc hDd)=>Q r.
case:(ltP r 0)=>hr.
  have->:slice_flat_choice @^-1` metric_closed_ball Q r=set0.
    apply/seteqP;split=>y //=;rewrite /metric_closed_ball /=.
    rewrite real_norm_metric_distanceE=>h.
    have:=real_seminorm_nonnegative hNF.1 (Q-slice_flat_choice y);lra.
  exact:measure_measurable_empty hLeb.
pose D':=[set chi|C0 chi /\ Flat chi<=1].
pose M:=\bigcap_(chi in D')
  [set y | `|value k (inc Q) chi-value k (slice T hT y) chi|<=r].
have hD'c:countable D'.
  exact:(sub_countable (subset_card_le (fun chi (h:D' chi)=>h.1)) hCc).
have hM:measure_measurable Leb M.
  apply:(measure_measurable_countable_intersection hLeb hD'c)=>chi _.
  exact:slice_value_band.
apply:(measurable_set_null_modification hLeb slice_flat_choice_value _ hM).
move=>y hy.
have hy':inc (slice_flat_choice y)=slice T hT y.
  by apply:contrapT=>hn;apply:hy.
pose Z:=value k (inc Q-slice T hT y).
have hZ:FK k (inc Q-slice T hT y)=(NF (Q-slice_flat_choice y))%:E.
  have hinc:inc (Q-slice_flat_choice y)=inc Q-slice T hT y.
    by rewrite -hy';exact:linearB.
  by rewrite -hinc flat_current_norm_value.
have hZv:forall chi,value k (inc Q-slice T hT y) chi=
    value k (inc Q) chi-value k (slice T hT y) chi.
  by move=>chi;rewrite -!current_point_evaluation_values linearB.
rewrite /metric_closed_ball /= real_norm_metric_distanceE;split.
  move=>hMy;rewrite -lee_fin -hZ.
  apply:(slice_flat_dense_bound hCd hZ)=>chi hchi hchi1.
  by rewrite hZv;exact:(hMy chi (conj hchi hchi1)).
move=>hle chi [_ hchi1] /=;rewrite -hZv -lee_fin.
apply:(le_trans
  (current_flat_dual_unit_absolute (value k (inc Q-slice T hT y)) hchi1)).
by rewrite -/(FK k (inc Q-slice T hT y)) hZ lee_fin.
Qed.

End SliceFlatSeparable.
