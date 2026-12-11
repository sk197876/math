(** MK2.tex, thm:ho, proof of (est) for q >= 3, ll. 3040–3051: the
    final count. With L = Lambda (1 + F), the bounds of the step
    (Bst of [ho_step_omega_estimate], combined by [ho_step_jet_estimate])
    multiplied by rho^(q-1) are at most C L^((q+1)^2), C depending only
    on m, k, q and the constant Gamma of the step.

    - [ho_pb_le], [ho_pb_add], [ho_pb_mul], [ho_pb_exp]: bounds of the
      form c L^e for 1 <= L are stable under sums, products and powers;
    - [ho_omega_bound_ge0]: the bound of Omega_s is nonnegative;
    - [ho_step_constant], [ho_step_arith]: the final count, written for
      the order q + 3. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  RealPower RealPowerExponentOrder RealPowerDivision HoOmegaBound
  HoStepEstimate HoIngredientBounds HoTheoremBase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [ho_ge0]: nonnegativity of sums, products, quotients
    and powers of nonnegative reals (Federer 1.1, p. 8). *)
Local Ltac ho_ge0 := repeat first
  [ assumption | exact: ler0n | exact: ler01
  | exact: real_power_nonnegative | apply: exprn_ge0 | apply: mulrn_wge0
  | apply: divr_ge0 | apply: mulr_ge0 | apply: addr_ge0
  | rewrite invr_ge0 ].

Section HoPolyBound.
Variable R : realType.
Implicit Types (x y cx cy L : R).

(** Source for [ho_pb_le]: c L^e <= c L^e' for 1 <= L, 0 <= c, e <= e'
    (MK2 thm:ho, l. 3045). *)
Lemma ho_pb_le x cx L (ex e : nat) :
  1 <= L -> 0 <= cx -> (ex <= e)%N -> x <= cx * L ^+ ex -> x <= cx * L ^+ e.
Proof.
move=> hL hc he hx; apply: le_trans hx _; apply: ler_wpM2l=> //.
exact: ler_weXn2l.
Qed.

(** Source for [ho_pb_add]: sums of bounds c L^e (MK2 thm:ho, l. 3045). *)
Lemma ho_pb_add x y cx cy L (ex ey e : nat) :
  1 <= L -> 0 <= cx -> 0 <= cy -> (ex <= e)%N -> (ey <= e)%N ->
  x <= cx * L ^+ ex -> y <= cy * L ^+ ey -> x + y <= (cx + cy) * L ^+ e.
Proof.
move=> hL hcx hcy hxe hye hx hy; rewrite mulrDl.
by apply: lerD; [exact: ho_pb_le hx|exact: ho_pb_le hy].
Qed.

(** Source for [ho_pb_mul]: products of bounds c L^e (MK2 thm:ho,
    l. 3045). *)
Lemma ho_pb_mul x y cx cy L (ex ey : nat) :
  0 <= x -> 0 <= y -> x <= cx * L ^+ ex -> y <= cy * L ^+ ey ->
  x * y <= (cx * cy) * L ^+ (ex + ey).
Proof.
by move=> hx0 hy0 hx hy; rewrite exprD mulrACA; apply: ler_pM.
Qed.

(** Source for [ho_pb_exp]: powers of bounds c L^e (MK2 thm:ho,
    l. 3045). *)
Lemma ho_pb_exp x cx L (ex n : nat) :
  0 <= x -> x <= cx * L ^+ ex -> x ^+ n <= cx ^+ n * L ^+ (ex * n).
Proof.
move=> hx0 hx; rewrite exprM -exprMn.
by apply: lerXn2r; rewrite ?nnegrE //; exact: le_trans hx.
Qed.
End HoPolyBound.

Section HoStepArith.
Variables (R : realType) (m k : nat).
Local Notation a := ((m * k)%:R : R).
Local Notation b := ((m + k + m * k)%:R : R).
Local Notation M := (m%:R : R).

(** Source for [ho_omega_bound_ge0]: MK2 lem:ho:tower, l. 2700: the
    bound of Omega_s is nonnegative for nonnegative data. *)
Lemma ho_omega_bound_ge0 (t B1 BA Bf : R) (J p : nat) :
  0 < t -> 0 <= B1 -> 0 <= BA -> 0 <= Bf ->
  0 <= ho_omega_bound m k t B1 BA Bf J p.
Proof.
move=> ht h1 hA hf; elim: p=> [|[|p] ih] //=; move: ih=> /= ih.
have ht0 : 0 <= t := ltW ht.
apply: mulr_ge0=> //; apply: addr_ge0; first exact: divr_ge0.
apply: mulr_ge0; last exact: divr_ge0.
apply: mulr_ge0; last by do 2!apply: divr_ge0=> //; exact: exprn_ge0.
by apply: mulr_ge0=> //; exact: exprn_ge0.
Qed.

(** Source for [ho_step_constant]: MK2 thm:ho, ll. 3040–3051: the
    constant of the step of order q + 3, built from m, k, q and the
    constant Gamma of [ho_step_omega_estimate]. *)
Definition ho_step_constant (q : nat) (Gam : R) : R :=
  let c0 := 1 + b * 2 ^+ q.+1 * (2 + M) in
  let beta := (3 + 5 * M) * c0 ^+ q.+1 in
  let c1 := a * (1 * (b + b * b + k%:R * 2 ^+ q.+1 * (b * b)) * beta) in
  let c3 := M * (3 * 2 ^+ q.+2) +
    2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 * (c1 + b * b * (1 * beta))) +
    3 * (a * a) * M * (b * b * (1 * beta)) in
  (m ^ q.+3)%:R * ((m ^ q.+3)%:R * (Gam * (1 + 3 * 2 ^+ q.+2) * c3)).

(** Source for [ho_step_constant_ge0]: the constant is nonnegative. *)
Lemma ho_step_constant_ge0 (q : nat) (Gam : R) :
  0 <= Gam -> 0 <= ho_step_constant q Gam.
Proof.
move=> hG; rewrite /ho_step_constant; cbv zeta.
by ho_ge0.
Qed.

(** Source for [ho_step_arith]: MK2 thm:ho, ll. 3040–3051, with
    eq:ho:psi-bound and eq:ho:AO, l. 3020: the final count for the
    order q + 3, t = rho, B_f = rho F, the weight tau = r' - r with
    tau <= rho <= 3 2^(q+2) tau, and the bounds S_max, B_q+1, B_A,
    B_1 of HoIngredientBounds.v. *)
Lemma ho_step_arith (q : nat) (Gam rho Lam F tau delta Smax BJ BA B1 : R) :
  0 <= Gam -> 0 < rho -> 1 <= Lam -> rho <= Lam -> 0 <= F -> 0 < delta ->
  delta <= 1 -> 0 < tau -> tau <= rho -> rho <= 3 * 2 ^+ q.+2 * tau ->
  Smax = Lam + Lam * (2 * rho * (1 + 2 * M * F) + M * F) ->
  BJ = ho_jet_value_bound m k rho F Smax q.+1 ->
  BA = b * (b * BJ) ->
  B1 = a * (b * BJ +
    (b * (b * BJ) + k%:R * (2 ^+ q.+1 * (1 * F) * (b * (b * BJ))))) ->
  rho ^+ q.+2 * ((m ^ q.+3)%:R * \sum_(t : {ffun 'I_q.+3 -> 'I_m})
    (Gam * ho_step_partial_bound m k tau (BA / rho)
      (ho_omega_bound m k rho B1 BA (rho * F) q.+2 q.+1 / rho)
      (rho * F / rho ^+ q.+1 / rho) +
     real_power rho delta * (Gam * ho_step_partial_bound m k tau (BA / rho)
      (ho_omega_bound m k rho B1 BA (rho * F) q.+2 q.+1 / rho)
      (rho * F / rho ^+ q.+1 / rho) / real_power tau delta))) <=
  ho_step_constant q Gam * (Lam * (1 + F)) ^+ (q.+4 ^ 2).
Proof.
move=> hG hr hL1 hrL hF hd hd1 ht htr hrt hS hBJ hBA hB1.
set L := Lam * (1 + F).
have hM : 0 <= M := ler0n _ _.
have hLam0 : 0 <= Lam by lra.
have hL : 1 <= L by rewrite /L; nra.
have hLamL : Lam <= L by rewrite /L; nra.
have hrL' : rho <= L := le_trans hrL hLamL.
have hFL : F <= L by rewrite /L; nra.
have hrF : rho * F <= L by rewrite /L; nra.
have hr0 : 0 <= rho := ltW hr.
have hrF0 : 0 <= rho * F := mulr_ge0 hr0 hF.
(* S_max *)
have hi : 2 * rho * (1 + 2 * M * F) + M * F <= (2 + 5 * M) * L.
  have h1 : M * (rho * F) <= M * L := ler_wpM2l hM hrF.
  have h2 : M * F <= M * L := ler_wpM2l hM hFL.
  lra.
have hi0 : 0 <= 2 * rho * (1 + 2 * M * F) + M * F.
  by rewrite addr_ge0 ?mulr_ge0 ?addr_ge0 ?mulr_ge0.
have hSm0 : 0 <= Smax by rewrite hS addr_ge0 ?mulr_ge0.
have hS2 : Smax <= (3 + 5 * M) * L ^+ 2.
  have h3 := ler_pM hLam0 hi0 hLamL hi.
  have hLL : L <= L ^+ 2 by rewrite expr2; nra.
  rewrite hS expr2 in hLL *; lra.
(* the base of B_j *)
set c0 := 1 + b * 2 ^+ q.+1 * (2 + M).
have hb0 : 0 <= b * 2 ^+ q.+1 by rewrite mulr_ge0 ?exprn_ge0.
have hbase0 : 0 <= 1 + b * 2 ^+ q.+1 * (rho + rho * F + M * F).
  by rewrite addr_ge0 ?mulr_ge0 ?addr_ge0 ?mulr_ge0.
have hbase : 1 + b * 2 ^+ q.+1 * (rho + rho * F + M * F) <= c0 * L ^+ 1.
  have h1 : rho + rho * F + M * F <= (2 + M) * L.
    have h2 : M * F <= M * L := ler_wpM2l hM hFL.
    lra.
  have h3 := ler_wpM2l hb0 h1.
  rewrite expr1 /c0; lra.
(* B_j *)
set beta := (3 + 5 * M) * c0 ^+ q.+1.
have hc00 : 0 <= c0 by rewrite /c0 addr_ge0 ?mulr_ge0 ?addr_ge0.
have hbeta0 : 0 <= beta.
  by rewrite /beta mulr_ge0 ?addr_ge0 ?mulr_ge0 ?exprn_ge0.
have hBJ0 : 0 <= BJ by rewrite hBJ /ho_jet_value_bound mulr_ge0 ?exprn_ge0.
have hBJb : BJ <= beta * L ^+ q.+3.
  have h := ho_pb_mul hSm0 (exprn_ge0 q.+1 hbase0) hS2
    (ho_pb_exp q.+1 hbase0 hbase).
  by rewrite mul1n add2n in h; rewrite hBJ.
(* B_A and B_1 *)
have hBA0 : 0 <= BA by rewrite hBA !mulr_ge0.
have hB10 : 0 <= B1.
  by rewrite hB1; ho_ge0.
set cY := b + b * b + k%:R * 2 ^+ q.+1 * (b * b).
have hcY0 : 0 <= cY by rewrite /cY; ho_ge0.
set Yv := b + b * b + k%:R * 2 ^+ q.+1 * (b * b) * F.
have hY0 : 0 <= Yv by rewrite /Yv; ho_ge0.
have hYb : Yv <= cY * L ^+ 1.
  have hk0 : 0 <= k%:R * 2 ^+ q.+1 * (b * b) :> R.
    by ho_ge0.
  have h1 := ler_wpM2l hk0 hFL.
  have h2 : 0 <= b + b * b by rewrite addr_ge0 ?mulr_ge0.
  have h3 : b + b * b <= (b + b * b) * L by rewrite ler_peMr.
  rewrite /Yv /cY expr1; lra.
have hrB1 : rho * B1 <= a * (1 * cY * beta) * L ^+ q.+4.+1.
  have hrL1 : rho <= 1 * L ^+ 1 by rewrite mul1r expr1.
  have h := ho_pb_mul (mulr_ge0 hr0 hY0) hBJ0 (ho_pb_mul hr0 hY0 hrL1 hYb)
    hBJb.
  have -> : rho * B1 = a * (rho * Yv * BJ) by rewrite hB1 /Yv; ring.
  rewrite (_ : (1 + 1 + q.+3)%N = q.+4.+1) // in h.
  by apply: le_trans (ler_wpM2l (ler0n _ _) h) _; rewrite -[X in _ <= X]mulrA.
have hFBA : F * BA <= b * b * (1 * beta) * L ^+ q.+4.
  have hFL1 : F <= 1 * L ^+ 1 by rewrite mul1r expr1.
  have h := ho_pb_mul hF hBJ0 hFL1 hBJb.
  have -> : F * BA = b * b * (F * BJ) by rewrite hBA; ring.
  rewrite add1n in h.
  have hbb0 : 0 <= b * b by rewrite mulr_ge0.
  by apply: le_trans (ler_wpM2l hbb0 h) _; rewrite -[X in _ <= X]mulrA.
(* the three terms of the partial bound *)
have hr0' : rho != 0 := lt0r_neq0 hr.
have ht0 : tau != 0 := lt0r_neq0 ht.
have hrq : rho ^+ q != 0 := expf_neq0 _ hr0'.
have hNI : #|{: 'I_m * 'I_k}|%:R = a :> R by rewrite card_prod !card_ord.
set Om := ho_omega_bound m k rho B1 BA (rho * F) q.+2 q.+1.
have hOm0 : 0 <= Om by apply: ho_omega_bound_ge0.
have hOm : Om <= (2 + a) ^+ (2 * q.+1) *
    (2 ^+ q.+2 * (B1 + rho * F * BA / rho ^+ 2) / rho ^+ q).
  by have := ho_omega_bound_closed m k hr q.+2 q hB10 hBA0 hrF0; rewrite hNI.
set PB := ho_step_partial_bound m k tau (BA / rho) (Om / rho)
  (rho * F / rho ^+ q.+1 / rho).
have hPB : rho ^+ q.+2 * PB <=
    M * F * (rho / tau) + 2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 *
      (rho * B1 + F * BA)) + 3 * (a * a) * M * (F * BA).
  rewrite /PB /ho_step_partial_bound hNI mulrDr mulrDr.
  have e1 : rho ^+ q.+2 * (tau^-1 * ((rho * F / rho ^+ q.+1 / rho) *+ m)) =
      M * F * (rho / tau).
    by rewrite -mulr_natr !exprS; field; rewrite hr0' ht0 hrq.
  have e3 : rho ^+ q.+2 * (3 * (a * (a * (BA / rho))) *
      ((rho * F / rho ^+ q.+1 / rho) *+ m)) = 3 * (a * a) * M * (F * BA).
    by rewrite -mulr_natr !exprS; field; rewrite hr0' hrq.
  rewrite e1 e3 lerD2r lerD2l mulrCA ler_wpM2l //.
  have hp0 : 0 <= rho ^+ q.+2 / rho by rewrite divr_ge0 ?exprn_ge0.
  have h2 := ler_wpM2l hp0 hOm.
  have e2 : rho ^+ q.+2 / rho * ((2 + a) ^+ (2 * q.+1) *
      (2 ^+ q.+2 * (B1 + rho * F * BA / rho ^+ 2) / rho ^+ q)) =
      (2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 * (rho * B1 + F * BA).
    by rewrite !exprS expr0; field; rewrite hr0' hrq.
  rewrite e2 in h2; apply: le_trans h2.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /=; field.
(* the bound c3 L^(q+5) *)
have hrtk : rho / tau <= 3 * 2 ^+ q.+2 by rewrite ler_pdivrMr.
set c1 := a * (1 * cY * beta).
have hc10 : 0 <= c1 by rewrite /c1; ho_ge0.
set c3 := M * (3 * 2 ^+ q.+2) +
  2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 * (c1 + b * b * (1 * beta))) +
  3 * (a * a) * M * (b * b * (1 * beta)).
have hL5 : 1 <= L ^+ q.+4.+1 := exprn_ege1 _ hL.
have hLp n : 0 <= L ^+ n by rewrite exprn_ge0 // ltW // (lt_le_trans ltr01).
have hPB3 : rho ^+ q.+2 * PB <= c3 * L ^+ q.+4.+1.
  apply: le_trans hPB _.
  have -> : c3 * L ^+ q.+4.+1 = M * (3 * 2 ^+ q.+2) * L ^+ q.+4.+1 +
      2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 *
        (c1 * L ^+ q.+4.+1 + b * b * (1 * beta) * L ^+ q.+4.+1)) +
      3 * (a * a) * M * (b * b * (1 * beta) * L ^+ q.+4.+1).
    by rewrite /c3; ring.
  have hbb : 0 <= b * b * (1 * beta) by ho_ge0.
  have hFBA5 : F * BA <= b * b * (1 * beta) * L ^+ q.+4.+1.
    by apply: ho_pb_le hFBA.
  apply: lerD; first apply: lerD.
  - have h1 : M * F * (rho / tau) <= M * L * (3 * 2 ^+ q.+2).
      apply: ler_pM.
      + exact: mulr_ge0.
      + by rewrite divr_ge0 // ltW.
      + exact: ler_wpM2l.
      + exact: hrtk.
    apply: le_trans h1 _; rewrite mulrAC.
    apply: ler_wpM2l; first by ho_ge0.
    by rewrite -[X in X <= _]expr1; apply: ler_weXn2l.
  - apply: ler_wpM2l; first by ho_ge0.
    apply: ler_wpM2l; first by ho_ge0.
    by apply: lerD.
  - apply: ler_wpM2l; first by ho_ge0.
    exact: hFBA5.
(* the jet *)
have hPB0 : 0 <= PB.
  rewrite /PB /ho_step_partial_bound.
  by ho_ge0; exact: ltW.
set Bst := Gam * PB.
have hBst0 : 0 <= Bst by rewrite mulr_ge0.
have hratio : real_power rho delta / real_power tau delta <= 3 * 2 ^+ q.+2.
  rewrite -real_power_division //.
  have h1 : 1 <= rho / tau by rewrite ler_pdivlMr // mul1r.
  apply: le_trans hrtk.
  have := real_power_exponent_order_above_one h1 hd1.
  by rewrite real_power_one_exponent // divr_ge0 ?ltW.
have hrat0 : 0 <= real_power rho delta / real_power tau delta.
  by rewrite divr_ge0 ?real_power_nonnegative.
have e : Bst + real_power rho delta * (Bst / real_power tau delta) =
    Bst * (1 + real_power rho delta / real_power tau delta) by ring.
have hq : (q.+4.+1 <= q.+4 ^ 2)%N.
  by rewrite -mulnn mulSn -addn1 leq_add2l muln_gt0.
set mq := (m ^ q.+3)%:R : R.
have hmq : 0 <= mq := ler0n _ _.
rewrite ho_sum_ffun_const e -/mq.
have -> : ho_step_constant q Gam = mq * (mq * (Gam * (1 + 3 * 2 ^+ q.+2) * c3)).
  by [].
have e2 : rho ^+ q.+2 * (mq * (mq * (Bst * (1 + real_power rho delta /
    real_power tau delta)))) = mq * (mq * (Gam *
    ((1 + real_power rho delta / real_power tau delta) * (rho ^+ q.+2 * PB)))).
  by rewrite /Bst; ring.
rewrite e2; apply: le_trans (_ : _ <= mq * (mq * (Gam * ((1 + 3 * 2 ^+ q.+2) *
  (c3 * L ^+ q.+4.+1))))) _.
  apply: ler_wpM2l=> //; apply: ler_wpM2l=> //; apply: ler_wpM2l=> //.
  apply: ler_pM=> //; first by rewrite addr_ge0.
  - by rewrite mulr_ge0 ?exprn_ge0.
  - by rewrite lerD2l.
have hc30 : 0 <= c3 by rewrite /c3; ho_ge0.
have -> : mq * (mq * (Gam * ((1 + 3 * 2 ^+ q.+2) * (c3 * L ^+ q.+4.+1)))) =
    mq * (mq * (Gam * (1 + 3 * 2 ^+ q.+2) * c3)) * L ^+ q.+4.+1 by ring.
apply: ler_wpM2l; first by ho_ge0.
exact: ler_weXn2l.
Qed.
End HoStepArith.
