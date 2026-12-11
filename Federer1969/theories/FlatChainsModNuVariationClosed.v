(** Federer (1969), 4.2.26, p. 427: "the corresponding sequence of
    Daniell integrals ||R_i|| on K(U) converges weakly (see 2.5.19) to a
    Daniell integral ||T||^nu", used for the final assertion of p. 429,
    "int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= Lip(u) ||T||^nu{x: a < u(x)
    < b}".  Proof details supplied: for W open in U, ||T||^nu(W) <=
    liminf ||R_i||(W) (2.5.14, ||T||^nu(W) is the supremum of
    ||T||^nu(f) over test functions f of W); for F closed in U,
    limsup ||R_i||(F) <= ||T||^nu(F), because ||R_i||(U) = M(R_i) and
    limsup M(R_i) <= M^nu(T) = ||T||^nu(U).  Both are stated with
    eventual bounds. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentDomainGeometry
  SubtypeCompactHausdorff CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassRepresentation IntegralCurrentClassesUP
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuWeakVariation FlatChainsModNuVariationUnique
  FlatChainsModNuVariationMeasure FlatChainsModNuVariationSubadditive
  FlatChainsModNuSplitDifference.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP
  CompactSupportFunctionUP CompactOpenContentUP CompactOpenContentMeasureBound
  ExtendedRealBoundsUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_ereal_real_le]: Federer 4.2.26, p. 429, "We
    conclude"; supporting lemma: a nonnegative extended real number
    bounded by a real number is real. *)
Lemma nu_ereal_real_le (R:realType) (x : \bar R) (y:R):
  (0<=x)%E->(x<=y%:E)%E->x=(fine x)%:E.
Proof.
by move=>h0 h1; rewrite fineK // ge0_fin_numE // (le_lt_trans h1 (ltry _)).
Qed.

Section NuVariationClosed.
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
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation mu p Y hY:=(@NormalisedCurrent.measure R h2 n p U hU Y hY).

(** Source for [hh]: Federer 2.5.14, p. 107, "X is a locally compact
    Hausdorff space", for X = U; local abbreviation: U is Hausdorff. *)
Let hh:hausdorff_space UT:=set_type_hausdorff (@metric_hausdorff R XT).
(** Source for [hl]: Federer 2.5.14, p. 107, as for [hh]; local
    abbreviation: U is locally compact. *)
Let hl:locally_compact [set:UT]:=current_domain_locally_compact hU.

(** Source for [nu_variation_open_eventual]: Federer 4.2.26, p. 427,
    "||R_i|| on K(U) converges weakly (see 2.5.19) to a Daniell
    integral ||T||^nu", with 2.5.14, p. 107 (phi(V) = sup{lambda(f): f
    in K(X), 0 <= f <= 1, spt f c V} for open V).  Supporting lemma
    (proof detail supplied): ||T||^nu(W) <= liminf ||R_i||(W) for W open
    in U, as eventual bounds ||T||^nu(W) <= ||R_i||(W) + e. *)
Lemma nu_variation_open_eventual (K:Index) m (T:C m) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)) (W:set UT) (e:R):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->open W->0<e->
  exists N:nat,forall i,(N<=i)%N->
    (nu_weak_variation_measure hRr W<=mu m (Rs i) (hRr i) W+e%:E)%E.
Proof.
move=>hT hTK happ hMT hW he.
have hA:=nu_weak_variation_daniell hRr hT hTK happ hMT.
have hs:=compact_daniell_radon_measure_open hh hl hA hW.
have [hm [_ [_ htot]]]:=
  federer_4_2_26_variation_measure_total hRr hT hTK happ hMT.
set phi:=nu_weak_variation_measure hRr in htot hs *.
have hWT:(phi W<=phi [set:UT])%E by exact: measure_mono.
have eT:Mnu m T=(fine (Mnu m T))%:E.
  rewrite fineK // ge0_fin_numE // -htot; exact: measure_nonnegative.
have ew:phi W=(fine (phi W))%:E.
  apply: (@nu_ereal_real_le R _ (fine (Mnu m T))
    (measure_nonnegative hm W)).
  by rewrite -eT -htot.
set w:=fine (phi W) in ew.
have [f [hf hfW]]:exists f,is_compact_open_test_function W f/\
    w<nu_weak_variation_limit hRr f+e/2.
  apply/not_existsP=>hno.
  have:(phi W<=(w-e/2)%:E)%E.
    apply: (extended_real_supremum_least hs)=>_ [f [hf ->]].
    have:=hno f; rewrite lee_fin=>/not_andP [//|/negP].
    by rewrite -leNgt=>h; lra.
  by rewrite ew lee_fin; lra.
have he2:0<e/2 by lra.
have [N hN]:=nu_weak_variation_limit_eps hRr hT hTK happ hMT hf.1 he2.
exists N=>i hi.
have hb:=compact_open_test_representing_measure_bound
  (nu_variation_measure hRr i) (nu_variation_daniell_laws hRr i) hf.
move: (hN i hi); rewrite ltr_norml=>/andP [h1 _].
rewrite ew; apply: le_trans (leeD hb (lexx _)).
by rewrite -EFinD lee_fin; lra.
Qed.

(** Source for [nu_variation_closed_eventual]: Federer 4.2.26, p. 427,
    as for [nu_variation_open_eventual], with "||T||^nu(U) = M^nu(T)"
    and "M(R_i) -> M^nu(T)" (p. 426).  Supporting lemma (proof detail
    supplied): for F closed in U, limsup ||R_i||(F) <= ||T||^nu(F), as
    eventual bounds ||R_i||(F) <= ||T||^nu(F) + e; F is measurable for
    the Radon measures ||R_i|| and ||T||^nu. *)
Lemma nu_variation_closed_eventual (K:Index) m (T:C m) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)) (F:set UT) (e:R):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->open (~` F)->
  0<e->exists N:nat,forall i,(N<=i)%N->
    (mu m (Rs i) (hRr i) F<=nu_weak_variation_measure hRr F+e%:E)%E.
Proof.
move=>hT hTK happ hMT hF he.
have [hm [hr [_ htot]]]:=
  federer_4_2_26_variation_measure_total hRr hT hTK happ hMT.
have he2:0<e/2 by lra.
have [N1 hN1]:=nu_variation_open_eventual hRr hT hTK happ hMT hF he2.
have [N2 hN2]:=happ.2.2.2.1 _ he2.
exists (maxn N1 N2)=>i hi.
have hi1:(N1<=i)%N by exact: leq_trans (leq_maxl _ _) hi.
have hi2:(N2<=i)%N by exact: leq_trans (leq_maxr _ _) hi.
have hmi:=nu_variation_measure hRr i.
have ePi:=nu_radon_closed_measurable (nu_variation_radon hRr i) hF setT.
have ePhi:=nu_radon_closed_measurable hr hF setT.
rewrite setTI setTD in ePi ePhi.
have eM:=@current_represented_mass_total R h2 n m U hU (Rs i) (hRr i).
set phi:=nu_weak_variation_measure hRr in htot ePhi hN1 *.
set mi:=mu m (Rs i) (hRr i) in eM ePi hN1 *.
have eT:Mnu m T=(fine (Mnu m T))%:E.
  rewrite fineK // ge0_fin_numE // -htot; exact: measure_nonnegative.
set t:=fine (Mnu m T) in eT.
have hMi:(mi setT<=(t+e/2)%:E)%E by rewrite -eM EFinD -eT; exact: hN2.
have hTt:(phi setT<=t%:E)%E by rewrite htot eT.
have ea:=nu_ereal_real_le (measure_nonnegative hmi _)
  (le_trans (measure_mono hmi (subsetT F)) hMi).
have eb:=nu_ereal_real_le (measure_nonnegative hmi _)
  (le_trans (measure_mono hmi (subsetT (~` F))) hMi).
have ec:=nu_ereal_real_le (measure_nonnegative hm _)
  (le_trans (measure_mono hm (subsetT F)) hTt).
have ed:=nu_ereal_real_le (measure_nonnegative hm _)
  (le_trans (measure_mono hm (subsetT (~` F))) hTt).
rewrite -/mi in ea eb; rewrite -/phi in ec ed.
move: (hN1 i hi1) hMi ePhi.
rewrite -/mi ePi htot eT ea eb ec ed -!EFinD !lee_fin=>k1 k2 [k3].
lra.
Qed.

End NuVariationClosed.
