(** Federer (1969), 4.2.26, pp. 427-428: for approximating sequences
    R1_i, R2_i, R3_i of T_1, T_2 and T_1 + T_2, a Lipschitzian u and
    E_r = {x: u(x) <= r}, the F^nu_C limits S1_r, S2_r, S3_r of the
    restrictions R1_i, R2_i, R3_i restricted E_r satisfy S3_r = S1_r +
    S2_r modulo nu for L^1 almost all r ([nu_sublevel_limit_sum_ae]).
    This is the step behind "||T_1 + T_2||^nu <= ||T_1||^nu +
    ||T_2||^nu" on p. 428; the argument is that of p. 427 ("by addition
    of the inequalities ... L^1 almost all real numbers belong to the
    set Gamma"), applied to a fast subsequence of R3_i - R1_i - R2_i. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP NormalCurrentsUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone FlatChainsModNuSize
  FlatChainsModNuSlice FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuSublevelLimit FlatChainsModNuBoundaryApprox.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_zmod_four]: Federer 4.2.26, p. 428, "||T_1 +
    T_2||^nu <= ||T_1||^nu + ||T_2||^nu"; supporting identity in an
    additive group, used to split S1 + S2 - S3. *)
Lemma nu_zmod_four (V:zmodType) (x1 x2 x3 g1 g2 g3:V):
  (x1+g1)+(x2+g2)-(x3+g3)=x1+x2-x3-(g3-(g1+g2)).
Proof.
by rewrite (opprB g3 (g1+g2)) (addrACA (x1+x2) (-x3) (g1+g2) (-g3))
  -(opprD x3 g3) (addrACA x1 x2 g1 g2).
Qed.

(** Source for [nu_zmod_three]: Federer 4.2.26, p. 428, as for
    [nu_zmod_four]; supporting identity: r3 - (r1 + r2) = (r3 - (t1 +
    t2)) - ((r1 - t1) + (r2 - t2)). *)
Lemma nu_zmod_three (V:zmodType) (r1 r2 r3 t1 t2:V):
  r3-(r1+r2)=(r3-(t1+t2))-((r1-t1)+(r2-t2)).
Proof.
rewrite (addrACA r1 (-t1) r2 (-t2)) -(opprD t1 t2)
  (opprB (r1+r2) (t1+t2)).
by rewrite -(addrA r3 (-(t1+t2))) (addKr (t1+t2) (-(r1+r2))).
Qed.

Section NuSublevelSum.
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
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K1 K2 K3 CC:Index.
Hypothesis hK1:forall x,smooth_compact_carrier K1 x->
  Int (smooth_compact_carrier CC) x.
Hypothesis hK2:forall x,smooth_compact_carrier K2 x->
  Int (smooth_compact_carrier CC) x.
Hypothesis hK3:forall x,smooth_compact_carrier K3 x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variables T1 T2:C m.
Variables R1 R2 R3:nat->C m.
Variable hr1:forall i,reprC m (R1 i).
Variable hr2:forall i,reprC m (R2 i).
Variable hr3:forall i,reprC m (R3 i).
Hypothesis happ1:nu_approximating_sequence nu K1 T1 R1.
Hypothesis happ2:nu_approximating_sequence nu K2 T2 R2.
Hypothesis happ3:nu_approximating_sequence nu K3 (T1+T2) R3.

Local Notation lim_res S Rs hr r:=(forall e:R,0<e->exists N:nat,forall i,
  (N<=i)%N->(Fnu CC m (S-res u hLip m (Rs i) (hr i) r)<e%:E)%E).

(** Source for [nu_sublevel_limit_sum_ae]: Federer 4.2.26, p. 428, "if
    T_j in F_m(U) with M^nu(T_j) < oo for j = 1, 2, then ||T_1 +
    T_2||^nu <= ||T_1||^nu + ||T_2||^nu".  Supporting lemma (proof
    detail supplied): for L^1 almost all r in (a,b), F^nu_C limits
    S1, S2, S3 of R1_i, R2_i, R3_i restricted E_r satisfy
    F^nu_C(S1 + S2 - S3) = 0.  D_i = R3_i - (R1_i + R2_i) belongs to
    I_(m,L)(U), L = K1 u K2 u K3, and F^nu_L(D_i) -> 0; a subsequence
    with F^nu_L(D_phi(k)) <= 2^-(k+1) has summable F^nu_C[D_phi(k)
    restricted E_r] for L^1 almost all r (as for Gamma, p. 427). *)
Lemma nu_sublevel_limit_sum_ae (a b:R):
  a<b->
  measure_almost_everywhere_on L1 `]a,b[ [set r|forall S1 S2 S3:C m,
    lim_res S1 R1 hr1 r->lim_res S2 R2 hr2 r->lim_res S3 R3 hr3 r->
    Fnu CC m (S1+S2-S3)=0].
Proof.
move=> hab.
have hL1m:=lebesgue_scalar_is_measure R.
pose L:=Un (Un K1 K2) K3.
have hLC x:smooth_compact_carrier L x->Int (smooth_compact_carrier CC) x.
  by case=>[[hx|hx]|hx]; [exact: hK1|exact: hK2|exact: hK3].
have [hI1 [_ [hF1 _]]]:=happ1.
have [hI2 [_ [hF2 _]]]:=happ2.
have [hI3 [_ [hF3 _]]]:=happ3.
have hL1 i:IntgIn L m (R1 i).
  exact: (@integral_current_compact_monotone R h2 n U hU K1 L
    (fun x hx=>or_introl (or_introl hx)) m _ (hI1 i)).
have hL2 i:IntgIn L m (R2 i).
  exact: (@integral_current_compact_monotone R h2 n U hU K2 L
    (fun x hx=>or_introl (or_intror hx)) m _ (hI2 i)).
have hL3 i:IntgIn L m (R3 i).
  exact: (@integral_current_compact_monotone R h2 n U hU K3 L
    (fun x hx=>or_intror hx) m _ (hI3 i)).
pose D i:=R3 i-(R1 i+R2 i).
have hW i:IntgIn L m (R1 i+R2 i) by exact: integral_current_add_supported.
have hDI i:IntgIn L m (D i).
  exact: integral_current_add_supported (hL3 i)
    (integral_current_negate_supported (hW i)).
have hDr i:reprC m (D i) := (integral_current_normal_supported (hDI i)).1.1.1.
have hWr i:reprC m (R1 i+R2 i) :=
  (integral_current_normal_supported (hW i)).1.1.1.
have hfin (E:Index) (Y:C m):IntgIn E m Y->(M m Y< +oo)%E.
  move=> hY; exact: rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported hY).
(* restriction of D_i *)
have hlin i r:res u hLip m (D i) (hDr i) r=res u hLip m (R3 i) (hr3 i) r-
    (res u hLip m (R1 i) (hr1 i) r+res u hLip m (R2 i) (hr2 i) r).
  have hW1:reprC m (1*:R1 i+R2 i) by rewrite scale1r; exact: hWr.
  have hW1M:(M m (1*:R1 i+R2 i)< +oo)%E.
    by rewrite scale1r; exact: hfin _ _ (hW i).
  have e1:=@nu_flat_sublevel_linear R h2 n U hU u hLip m 1 (R1 i) (R2 i)
    (hr1 i) (hr2 i) hW1 r (hfin _ _ (hI1 i)) (hfin _ _ (hI2 i)) hW1M.
  have e1':res u hLip m (R1 i+R2 i) (hWr i) r=
      res u hLip m (R1 i) (hr1 i) r+res u hLip m (R2 i) (hr2 i) r.
    rewrite -(scale1r (res u hLip m (R1 i) (hr1 i) r)) -e1.
    by apply: (@nu_flat_sublevel_congr R h2 n U hU u hLip); rewrite scale1r.
  have hN:reprC m ((-1)*:(R1 i+R2 i)+R3 i).
    by rewrite scaleN1r addrC; exact: hDr.
  have hNM:(M m ((-1)*:(R1 i+R2 i)+R3 i)< +oo)%E.
    by rewrite scaleN1r addrC; exact: hfin _ _ (hDI i).
  have e2:=@nu_flat_sublevel_linear R h2 n U hU u hLip m (-1) (R1 i+R2 i)
    (R3 i) (hWr i) (hr3 i) hN r (hfin _ _ (hW i)) (hfin _ _ (hI3 i)) hNM.
  have e3:=@nu_flat_sublevel_congr R h2 n U hU u hLip m _ _ (hDr i) hN r
    (esym (etrans (congr1 (fun z=>z+R3 i) (scaleN1r (R1 i+R2 i)))
      (addrC _ _))).
  by rewrite e3 e2 e1' scaleN1r addrC.
(* F^nu_L(D_i) -> 0 *)
have hFL E (Y:C m):(forall x,smooth_compact_carrier E x->
    smooth_compact_carrier L x)->(Fnu L m Y<=Fnu E m Y)%E.
  by move=> hE; apply: nu_flat_size_mono.
have hFD e:0<e->exists N:nat,forall i,(N<=i)%N->(Fnu L m (D i)<=e%:E)%E.
  move=> he; have he3:0<e/3 by rewrite divr_gt0.
  have [N1 hN1]:=hF1 _ he3; have [N2 hN2]:=hF2 _ he3.
  have [N3 hN3]:=hF3 _ he3.
  exists (maxn N1 (maxn N2 N3))=> i hi.
  have hi1:(N1<=i)%N by exact: leq_trans (leq_maxl _ _) hi.
  have hi2:(N2<=i)%N.
    by apply: leq_trans hi; rewrite leq_max leq_maxl orbT.
  have hi3:(N3<=i)%N.
    by apply: leq_trans hi; rewrite leq_max leq_maxr !orbT.
  rewrite /D (nu_zmod_three (R1 i) (R2 i) (R3 i) T1 T2).
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu L m _ _) _.
  rewrite nu_flat_size_opp.
  apply: le_trans (leeD (lexx _)
    (@nu_flat_size_add_any R h2 n U hU nu L m _ _)) _.
  have ->:e=e/3+(e/3+e/3) by field.
  rewrite !EFinD; apply: leeD.
    exact: le_trans (hFL K3 _ (fun x hx=>or_intror hx)) (hN3 i hi3).
  apply: leeD.
    exact: le_trans (hFL K1 _ (fun x hx=>or_introl (or_introl hx)))
      (hN1 i hi1).
  exact: le_trans (hFL K2 _ (fun x hx=>or_introl (or_intror hx)))
    (hN2 i hi2).
(* a fast subsequence *)
pose q k:=(2^-1:R)^+k.+1.
have hq0 k:0<q k by rewrite /q exprn_gt0 // invr_gt0.
have hN k:exists N:nat,forall i,(N<=i)%N->(Fnu L m (D i)<=(q k)%:E)%E.
  exact: hFD.
have [Nk hNk]:=choice hN.
pose phi k:=(k+\sum_(l<k.+1) Nk l)%N.
have hge k:(k<=phi k)%N by rewrite /phi leq_addr.
have hgeN k:(Nk k<=phi k)%N.
  by rewrite /phi big_ord_recr /= addnA; exact: leq_addl.
have hsum:exists B:R,forall N,
    (\sum_(k<N) Fnu L m (D (phi k))<=B%:E)%E.
  exists 1=> N.
  apply: (@le_trans _ _ (\sum_(k<N) (q k)%:E)%E).
    by apply: lee_sum=> k _; exact: hNk.
  rewrite sumEFin lee_fin.
  have hgeo k0 : \sum_(k<k0) q k = 1 - (2^-1:R)^+k0.
    elim: k0=>[|k0 ih]; first by rewrite big_ord0 expr0 subrr.
    by rewrite big_ord_recr /= ih /q !exprS; lra.
  rewrite hgeo; have hp:0<=(2^-1:R)^+N by rewrite exprn_ge0 // invr_ge0.
  lra.
have hser:=nu_sublevel_series_ae hLip hLC (fun k=>hDr (phi k)) hab
  (fun k=>hDI (phi k)) hsum.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono hL1m _
  ((measure_almost_everywhere_on_implication _ _ _).1 hser)).
move=> r hr hrab S1 S2 S3 h1 h2' h3.
have [B hB]:=hr hrab.
have hS0:=@nu_flat_size_nonnegative R h2 n U hU CC nu m (S1+S2-S3).
apply/eqP; rewrite eq_le hS0 andbT.
apply/lee_addgt0Pr=> e he; rewrite add0e.
have he4:0<e/4 by rewrite divr_gt0.
have ha0 k:(0<=Fnu CC m (res u hLip m (D (phi k)) (hDr (phi k)) r))%E.
  exact: (@nu_flat_size_nonnegative R h2 n U hU CC nu m).
have [N0 hN0]:=nu_series_tail_small ha0 hB he4.
have [N1 hN1]:=h1 _ he4; have [N2 hN2]:=h2' _ he4; have [N3 hN3]:=h3 _ he4.
pose k0:=maxn N0 (maxn N1 (maxn N2 N3)).
have hk0:(N0<=k0)%N by exact: leq_maxl.
have hk1:(N1<=phi k0)%N.
  by apply: leq_trans (hge k0); rewrite leq_max leq_maxl orbT.
have hk2:(N2<=phi k0)%N.
  by apply: leq_trans (hge k0); rewrite !leq_max leqnn !orbT.
have hk3:(N3<=phi k0)%N.
  by apply: leq_trans (hge k0); rewrite !leq_max leqnn !orbT.
have hD0:=hN0 k0 k0.+1 hk0 (leqnSn k0); rewrite big_nat1 in hD0.
set i:=phi k0 in hk1 hk2 hk3 hD0.
set g1:=res u hLip m (R1 i) (hr1 i) r in hN1.
set g2:=res u hLip m (R2 i) (hr2 i) r in hN2.
set g3:=res u hLip m (R3 i) (hr3 i) r in hN3.
have e4:=nu_zmod_four (S1-g1) (S2-g2) (S3-g3) g1 g2 g3.
rewrite !subrK in e4; rewrite e4 -/g1 -/g2 -/g3.
rewrite hlin in hD0.
apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu CC m _ _) _.
rewrite nu_flat_size_opp.
apply: le_trans (leeD (@nu_flat_size_add_any R h2 n U hU nu CC m _ _)
  (lexx _)) _.
rewrite nu_flat_size_opp.
apply: le_trans (leeD (leeD (@nu_flat_size_add_any R h2 n U hU nu CC m _ _)
  (lexx _)) (lexx _)) _.
have ->:e=e/4+e/4+e/4+e/4 by field.
rewrite !EFinD; apply: leeD; last exact: ltW.
apply: leeD; last exact: ltW (hN3 _ hk3).
by apply: leeD; apply: ltW; [exact: hN1|exact: hN2].
Qed.

End NuSublevelSum.
