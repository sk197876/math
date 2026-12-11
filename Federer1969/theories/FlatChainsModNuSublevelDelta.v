(** Federer (1969), 4.2.26, p. 428: "Returning to the construction
    discussed in the preceding paragraph we observe that L^1 almost all
    real numbers belong to the set Delta = Gamma restricted {r: ||T||^nu
    u^-1{r} = 0}, and that r in Delta implies ... (T)^nu restricted E_r
    = (S_r)^nu for r in Delta".  As in [federer_4_2_26_sublevel_limits]
    the almost-everywhere statement is proved on every interval (a,b)
    with a < inf u(K), sup u(K) < b.  Proof detail: the levels with
    ||T||^nu u^-1{r} > 0 form a countable set (2.1.6(2): disjoint
    measurable sets of positive measure in a sigma-finite measure),
    hence an L^1 null set. *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP CurrentDomainRadonSigmaFinite
  IntegralCurrentClassesUP FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuSublevelLimit FlatChainsModNuSplit
  FlatChainsModNuSublevelSplit.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  MeasureAlmostUP MeasureFiniteClosure RadonMeasureUP LebesgueScalarMeasure
  PositiveClosedSubsets.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.


Section NuSublevelDelta.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation splitW p A T X0:=(@nu_split_witness R h2 n U hU nu p A T X0).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variable Rs:nat->C m.
Hypothesis hRI:forall i,IntgIn K m (Rs i).
Variable hRr:forall i,reprC m (Rs i).
Variable hDr:forall i,reprC m (Rs i.+1-Rs i).
Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.

(** Source for [nu_sublevel_delta]: Federer 4.2.26, p. 428, "the set
    Delta = Gamma restricted {r: ||T||^nu u^-1{r} = 0}".  Definition
    (Gamma is [nu_sublevel_gamma], u^-1{r} is taken in U). *)
Definition nu_sublevel_delta:set R:=[set r|
  @nu_sublevel_gamma R h2 n U hU nu u hLip CC m Rs hDr r/\
  nuvar m T [set x:UT|u (set_val x)=r]=0%E].

(** Source for [federer_4_2_26_sublevel_delta]: Federer 4.2.26, p. 428,
    "L^1 almost all real numbers belong to the set Delta ..., and that r
    in Delta implies ||T||^nu = ||S_r||^nu + ||T - S_r||^nu, ||S_r||^nu(U
    ~ E_r) = 0 = ||T - S_r||^nu(E_r) ...; thus (T)^nu restricted E_r =
    (S_r)^nu for r in Delta".  Direct formalisation: Delta has full L^1
    measure in (a,b), and for r in Delta there is an F^nu_C limit S_r in
    F_(m,C)(U) of R_i restricted E_r which witnesses that E_r splits T
    modulo nu and is congruent to (T)^nu restricted E_r.  The hypotheses
    are those of an approximating sequence (p. 426) and of
    [federer_4_2_26_sublevel_limits]. *)
Theorem federer_4_2_26_sublevel_delta (a b:R):
  (Mnu m T< +oo)%E->
  (exists B:R,forall N,(\sum_(i<N) Fnu K m (Rs i.+1-Rs i)<=B%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  (forall x,smooth_compact_carrier K x->a<u x<b)->a<b->
  measure_almost_everywhere_on L1 `]a,b[ nu_sublevel_delta/\
  forall r,nu_sublevel_delta r->exists S:C m,IFIn CC m S/\
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)/\
    splitW m [set x:UT|u (set_val x)<=r] T S/\
    Cong m S (@nu_split_part R h2 n U hU nu m [set x:UT|u (set_val x)<=r] T).
Proof.
move=>hMT hsum hRF hRM hab hlt.
have [hG hS]:=federer_4_2_26_sublevel_limits (CC:=CC) hLip hKC hRI hRr hDr
  hT hTK hMT hsum hRF hRM hab hlt.
split; last first.
  move=>r [hr hz]; have [S [hSC [hSlim _]]]:=hS r hr.
  exists S; split=>//; split=>//; split.
    exact (federer_4_2_26_sublevel_split hKC hRI hT hTK hMT hRF hRM hSC
      hSlim hz).
  exact (federer_4_2_26_sublevel_split_part hKC hRI hT hTK hMT hRF hRM hSC
    hSlim hz).
have [hmT [hrT _]]:=nu_variation_total hT hMT.
have hL1:=@lebesgue_scalar_is_measure R.
pose Z:=[set r|(0<nuvar m T [set x:UT|u (set_val x)=r])%E].
have hZc:countable Z.
  apply: (@measure_countably_measurable_disjoint_fibres_countable R UT
    (nuvar m T) hmT (fun x=>u (set_val x))).
    move=>r; have [hLo hWo]:=nu_level_open U hLip r.
    have ->:[set x:UT|u (set_val x)=r]=
        ~` ([set x:UT|u (set_val x)<r] `|` [set x:UT|r<u (set_val x)]).
      apply/seteqP; split=>x /=.
        by move=>hx [h|h]; move: h; rewrite /= hx ltxx.
      move=>hx; apply/eqP; rewrite eq_le !leNgt; apply/andP; split;
        apply/negP=>h; apply: hx; [right|left]; exact: h.
    apply: measure_measurable_complement.
    exact (radon_open_measurable hrT (openU hLo hWo)).
  exact: current_domain_radon_countably_measurable hmT hrT.
have hZ0:L1 Z=0%E.
  apply: (countable_null_singletons_null hL1 hZc)=>r _.
  exact: lebesgue_scalar_singleton.
rewrite /measure_almost_everywhere_on.
apply: (measure_null_subset hL1 (B:=(`]a,b[ `\` @nu_sublevel_gamma R h2 n U
  hU nu u hLip CC m Rs hDr) `|` Z)); last first.
  by apply: (measure_null_union hL1); [exact: hG|exact: hZ0].
move=>r [hr hD].
have [hg|hg]:=pselect (@nu_sublevel_gamma R h2 n U hU nu u hLip CC m Rs hDr r).
  right; rewrite /Z /= lt_neqAle (measure_nonnegative hmT) andbT.
  by apply/eqP=>h; apply: hD; split=>//; rewrite -h.
by left.
Qed.

End NuSublevelDelta.
