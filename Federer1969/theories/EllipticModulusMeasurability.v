(** Federer (1969), 5.2.2, p. 533. The pointwise limits
    are continuous on the original open set, where their
    square integrals use restricted Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology lra.
From Federer Require Import EllipticEquicontinuity
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP
  MeasureUP MeasureAlmostBasic MeasureRestriction BorelRegularMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_pointwise_limit_continuous]:
    supporting continuous limits of Federer 5.2.2, p. 533.
    The local modulus is shared by all approximants. *)
Lemma elliptic_pointwise_limit_continuous (R : realType) (X Y : metricType R)
    (U : set X) (f : nat -> X -> Y) (g : X -> Y) :
  open U -> elliptic_uniform_modulus U f ->
  (forall x, U x -> (fun i => f i x) @ \oo --> g x) ->
  forall x, U x -> g @ nbhs x --> g x.
Proof.
move=> hU hMod hCvg x hx W hW.
have [e he hNear] := proj1 (metricType_numDomainType.nbhs_mdistP (g x) W) hW.
have he3 : 0 < e/3 by rewrite divr_gt0 // ltr0n.
have [d [hd hBound]] := hMod x hx (e/3) he3.
have hUx : nbhs x U by move: hU; rewrite openE=> /(_ x hx).
have [a ha hA] := proj1 (metricType_numDomainType.nbhs_mdistP x U) hUx.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
exists (Num.min d a); first by rewrite /= lt_min hd ha.
move=> y; change (mdist x y < Num.min d a -> W (g y)).
rewrite lt_min=> /andP [hyd hya]; apply: hNear.
have hy := hA y hya.
have hNearValue z : U z ->
    eventually [set i | mdist (g z) (f i z) < e/3].
  move=> hz.
  have hNb := @nbhsx_ballx R Y (g z) (e/3) he3.
  rewrite ballEmdist in hNb.
  exact: (hCvg z hz _ hNb).
have [N _ hN] := hNearValue x hx.
have [M _ hM] := hNearValue y hy.
pose i := maxn N M.
have hxN : mdist (g x) (f i x) < e/3 := hN i (leq_maxl _ _).
have hyM : mdist (g y) (f i y) < e/3 := hM i (leq_maxr _ _).
have hMiddle := hBound i y hy hyd.
have h1 := metric_triangle (g x) (f i x) (g y).
have h2 := metric_triangle (f i x) (f i y) (g y).
rewrite (metric_sym (f i y) (g y)) in h2.
change (is_true (mdist (g x) (g y) < e)).
lra.
Qed.

(** Source for [elliptic_locally_continuous_measurable]:
    supporting measurability on the original open set in
    Federer 5.2.2, p. 533. The chosen representative may be
    arbitrary outside the set of integration. *)
Lemma elliptic_locally_continuous_measurable (R : realType)
    (X Y : topologicalType) (mu : set X -> \bar R) (U : set X)
    (g : X -> Y) :
  is_measure mu -> is_borel_regular_measure mu -> open U ->
  (forall x, U x -> g @ nbhs x --> g x) ->
  is_measure_measurable_function (measure_restrict mu U) (partial_function_total g).
Proof.
move=> hm hRegular hU hCvg.
have hnu := measure_restrict_is_measure hm U.
constructor.
- rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hnu.
- move=> W hW; rewrite partial_function_total_preimage.
  pose A := g @^-1` W.
  pose B := U `&` A.
  have hB : open B.
    rewrite openE=> x [hx hAx].
    have hUx : nbhs x U by move: hU; rewrite openE=> /(_ x hx).
    have hAx' : nbhs x A.
      exact: (hCvg x hx W (open_nbhs_nbhs (conj hW hAx))).
    exact: filterI hUx hAx'.
  have hMeas := @measure_restrict_measurable R X mu U B
    (borel_regular_open_measurable hRegular hB).
  move=> T; have hSplit := hMeas T.
  rewrite /measure_restrict in hSplit *.
  have hI : U `&` (T `&` B) = U `&` (T `&` A).
    apply/seteqP; split=> x; [by move=> [hx [ht [_ ha]]]|by move=> [hx [ht ha]]].
  have hD : U `&` (T `\` B) = U `&` (T `\` A).
    apply/seteqP; split=> x.
    - move=> [hx [ht hn]]; split=> //; split=> //; by move=> ha; apply: hn.
    - move=> [hx [ht hn]]; split=> //; split=> //; by move=> [_ ha]; apply: hn.
  by rewrite hI hD in hSplit.
Qed.
