using Quotes;
using static Quotes.QuoteModule;

// Reads an order per line and writes its answer, for test.py. The price comes from gen/Quote.g.cs, generated from quote.quod.
var output = new StreamWriter(Console.OpenStandardOutput());
while (Console.ReadLine() is { } text)
{
    var parts = text.Split(';');
    var head = parts[0].Split(' ');
    var lines = parts.Skip(1).Select(p => p.Split(' ')).Select(p => new Line(long.Parse(p[0]), long.Parse(p[1]), VatOf(p[2]))).ToList();
    Client client = head[0] switch { "Standard" => new Client.Standard(), "Loyal" => new Client.Loyal(), _ => new Client.Partner() };
    Option.Option_Promo promo = head[2] == "-" ? new Option.Option_Promo.None()
        : new Option.Option_Promo.Some(new Promo(GiftOf(head[2], long.Parse(head[3])), long.Parse(head[4]), long.Parse(head[5])));
    output.Write(AnswerOf(new Order(lines, client, promo, long.Parse(head[1]))) switch
    {
        Answer.Refused { F0: Refusal.WrongLine wrong } => $"WrongLine {wrong.F0}",
        Answer.Refused refused => refused.F0.GetType().Name,
        Answer.Priced priced => Written(priced.F0),
        _ => throw new InvalidOperationException(),
    });
    output.Write('\n');
}
output.Flush();

static Vat VatOf(string name) => name switch { "Normal" => new Vat.Normal(), "Middle" => new Vat.Middle(), _ => new Vat.Reduced() };

static Gift GiftOf(string kind, long value) => kind == "Percent" ? new Gift.Percent(value) : new Gift.Amount(value);

static string Written(QuoteModule.Quote q)
{
    var s = q.Sums;
    return $"{s.Subtotal} {s.ClientOff} {s.Fate.GetType().Name} {s.PromoAsked} {s.Cap} {s.PromoOff} {s.Goods} {s.Shipping} {s.VatNormal} {s.VatMiddle} {s.VatReduced} {s.Total}"
        + string.Concat(q.Rows.Select(r => $";{r.Amount} {r.Share} {r.Net}"));
}
